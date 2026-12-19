/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Computability.Ram.Compiler.Language.Program.Registry
import Complexity.Computability.Ram.Compiler.Language.Arena.Measured.Bound
import Complexity.Computability.Ram.Compiler.Language.Program.Wrapper
import Complexity.Computability.Ram.Compiler.Language.Program.Packing
import Complexity.Computability.Ram.Compiler.Language.Program.Uncurry
import Complexity.Computability.Ram.Compiler.Language.Arena.Tactic
import Complexity.Computability.Ram.Compiler.Language.Arena.CostTactic
import Complexity.Language.Linking.Extension

/-!
# Composing generated source wrappers from operation certificates

`program_wrapper_measured` and `program_wrapper_cost` follow the typed source
body, trying optional bracketed hints before the active `[program_measured]`
and `[program_cost]` theorems. The first usable certificate wins at each call.
A registered measurement may also carry the matching registered cost bound.
Both passes retain real call boundaries and their depth.
Existing `Program.extend` and `Program.link` constructions supply checked table
embeddings; function names, record fields and argument counts are not special
cased. Unsupported loops remain proof obligations.

At measured call boundaries, actual state projections and proved local
equalities reuse prior callee observations. Exact unchanged-heap/cursor facts
can therefore feed the next call without unfolding that operation's body;
no preservation fact is assumed for an arbitrary call.

A cost index may be supplied with `at`. Without it, only the actual source
environment or its ordinary right-associated value tuple is reconstructed and
checked against the certificate's argument function. Mathematical data are not
decoded from pointers, and arbitrary resource indices are not guessed.

An unspecified bound is inferred directly from the structural cost rules. A
witness introduced before the input and width binders stays uniform in them;
only the supplied operation budget may depend on the chosen mathematical size.
An explicitly supplied bound retains the separate numerical comparison.

The passes reuse the existing arena proof rules and compiler costs. They do not
add an interpreter, synthesize mathematical invariants, or infer resource facts
from the desired answer. Input ranges, current-heap preconditions and numerical
comparisons remain genuine proof obligations when existing facts do not close them.
-/

namespace Complexity.Program.WrapperTactic

open Lean Meta Elab Tactic
open Language Ram.LanguageCompiler

private structure Embedding where
  proof : Lean.Expr
  path : Array Lean.Expr

private partial def findEmbedding? (source target : Lean.Expr)
    (accept : Lean.Expr → MetaM Bool) : MetaM (Option Embedding) := do
  if ← withNewMCtxDepth <| isDefEq source target then
    let proof ← mkAppM ``Language.Program.Embeds.refl #[source]
    return if ← accept proof then some ⟨proof, #[]⟩ else none
  let through (imported next : Lean.Expr) : MetaM (Option Embedding) := do
    let compose := fun proof => mkAppM ``Language.Program.Embeds.trans #[proof, next]
    let some earlier ← findEmbedding? source imported (fun proof => do accept (← compose proof))
      | return none
    let proof ← compose earlier.proof
    return some ⟨proof, earlier.path.push proof⟩
  if let some extended ← whnfUntil target ``Language.Program.extend then
    let fields := extended.getAppArgs
    let imported := fields[1]!
    return ← through imported (← mkAppM ``Language.Program.embeds_extend
      #[imported, fields[2]!, fields[3]!])
  if let some linked ← whnfUntil target ``Language.Program.link then
    let fields := linked.getAppArgs
    for side in #[true, false] do
      let imported := fields[if side then 2 else 3]!
      let next ← mkAppM (if side then ``Language.Program.embeds_link_left
        else ``Language.Program.embeds_link_right) #[fields[2]!, fields[3]!]
      if let some found ← through imported next then return some found
  return none

private def embeddingMap (proof : Lean.Expr) : MetaM Lean.Expr := do
  let type ← instantiateMVars (← inferType proof)
  return type.getAppArgs[3]!

private def matchesFunction (embedding : Lean.Expr) (sourceFn targetFn : Lean.Expr) : MetaM Bool := do
  let mapped ← mkAppM ``Language.SignatureMap.toFun #[← embeddingMap embedding, sourceFn]
  withNewMCtxDepth <| isDefEq mapped targetFn

private partial def environmentValues (types env : Lean.Expr) : MetaM (Array Lean.Expr) := do
  let types ← whnf types
  if types.isAppOf ``List.nil then return #[]
  unless types.isAppOf ``List.cons do
    throwError "the source argument types are not a resolved finite context"
  if env.isAppOf ``Language.Env.cons then
    let fields := env.getAppArgs
    return #[fields[2]!] ++ (← environmentValues types.getAppArgs[2]! fields[3]!)
  let head ← mkAppM ``Language.Env.head #[env]
  let tail ← mkAppM ``Language.Env.tail #[env]
  return #[head] ++ (← environmentValues types.getAppArgs[2]! tail)

private def valueTuple : List Lean.Expr → MetaM Lean.Expr
  | [] => pure (mkConst ``Unit.unit)
  | [value] => pure value
  | value :: rest => do mkAppM ``Prod.mk #[value, ← valueTuple rest]

private def rawIndex (type argumentFunction actualArgs : Lean.Expr) : MetaM Lean.Expr := do
  if ← withNewMCtxDepth <| isDefEq type (← inferType actualArgs) then
    if ← withNewMCtxDepth <| isDefEq (mkApp argumentFunction actualArgs) actualArgs then
      return actualArgs
  let envType ← inferType actualArgs
  let values ← environmentValues envType.getAppArgs[0]! actualArgs
  let tuple ← valueTuple values.toList
  unless ← withNewMCtxDepth <| isDefEq type (← inferType tuple) do
    throwError "supply this cost certificate's mathematical resource index with `at`"
  unless ← withNewMCtxDepth <| isDefEq (mkApp argumentFunction tuple) actualArgs do
    throwError "the structural source tuple does not reproduce the certificate arguments; use `at`"
  return tuple

private partial def sourceVariables (types : Lean.Expr) :
    MetaM (Array (Lean.Expr × Lean.Expr)) := do
  let types ← whnf types
  if types.isAppOf ``List.nil then return #[]
  unless types.isAppOf ``List.cons do return #[]
  let head := types.getAppArgs[1]!
  let tail := types.getAppArgs[2]!
  let here ← mkAppOptM ``Language.Var.here #[some tail, some head]
  let mut values := #[(head, here)]
  for (type, index) in ← sourceVariables tail do
    let lifted ← mkAppOptM ``Language.Var.there
      #[some tail, some type, some head, some index]
    values := values.push (type, lifted)
  return values

/-- Expose range observations already proved for each actual input variable. -/
private def inputRanges : TacticM Unit := withMainContext do
  let locals ← getLCtx
  for declaration in locals do
    let type := declaration.type.consumeMData.headBeta.consumeMData
    unless type.isAppOf ``Ram.LanguageCompiler.EnvFits do continue
    let arguments := type.getAppArgs
    for (type, index) in ← sourceVariables arguments[0]! do
      let proof := mkAppN (mkFVar declaration.fvarId) #[type, index]
      let proof ← Term.exprToSyntax proof
      let name := mkIdent (← mkFreshUserName `inputRange)
      evalTactic (← `(tactic| have $name:ident := $proof))
      Ram.LanguageCompiler.Tactic.normalizeSourceCoordinates
        #[``Ram.LanguageCompiler.ValueFits] (some (← `(Lean.Parser.Tactic.location| at $name:ident)))

private def finishLeaves : TacticM Unit := do
  unless (← getGoals).isEmpty do
    evalTactic (← `(tactic| all_goals try first | assumption | rfl | trivial))
  unless (← getGoals).isEmpty do
    Ram.LanguageCompiler.Tactic.normalizeSourceCoordinates
      #[``cast_eq, ``and_true, ``true_and]
    evalTactic (← `(tactic| all_goals try first | assumption | rfl | trivial))

private def recordCosts (embedding : Embedding) (fn : Lean.Expr) : TacticM Unit := do
  for proof in embedding.path do
    let equation ← mkAppM ``Ram.LanguageCompiler.callCost_embeds #[proof, fn]
    let equation ← Term.exprToSyntax equation
    let name := mkIdent (← mkFreshUserName `wrapperCallCost)
    evalTactic (← `(tactic| have $name:ident := $equation))

/-- Reuse exact observations of previous calls at the next call boundary.
Only equalities already proved in the local context are projected; in particular,
an arbitrary callee is never assumed to preserve the heap or allocation cursor. -/
private partial def observedEqualities (proof : Lean.Expr) : MetaM (Array Lean.Expr) := do
  let type := (← instantiateMVars (← inferType proof)).consumeMData.headBeta.consumeMData
  if type.isAppOf ``Eq then return #[proof]
  unless type.isAppOf ``And do return #[]
  let left ← observedEqualities (← mkAppM ``And.left #[proof])
  let right ← observedEqualities (← mkAppM ``And.right #[proof])
  return left ++ right

private def normalizeObservations : TacticM Unit := withMainContext do
  let mut equations := #[]
  for declaration in ← getLCtx do
    for proof in ← observedEqualities (mkFVar declaration.fvarId) do
      let proof ← Term.exprToSyntax proof
      equations := equations.push (← `(Lean.Parser.Tactic.simpLemma| $proof:term))
  unless equations.isEmpty do
    evalTactic (← `(tactic|
      simp (config := { failIfUnchanged := false }) only [$equations,*]))

private def normalizeCallEntry : TacticM Unit := withMainContext do
  liftMetaTactic1 fun goal => do
    let target ← instantiateMVars (← goal.getType)
    let fields := target.getAppArgs
    let entry := fields[9]!
    let locals ← mkAppM ``Language.State.locals #[entry]
    let heap ← mkAppM ``Language.State.heap #[entry]
    let entry ← mkAppM ``Language.State.mk #[locals, heap]
    goal.replaceTargetDefEq (mkAppN target.getAppFn (fields.set! 9 entry))
  Ram.LanguageCompiler.Tactic.normalizeSourceCoordinates #[``cast_eq]
  normalizeObservations

/-- Expose scalar equations from a newly introduced callee observation. Their
source result types reduce to the ordinary types expected by arithmetic tactics;
the operation, its heap and unrelated hypotheses are not unfolded. -/
private def introduceMeasured : TacticM Unit := do
  let (introduced, goal) ← (← getMainGoal).intro1
  replaceMainGoal [goal]
  withMainContext do
    for proof in ← observedEqualities (mkFVar introduced) do
      let equality ← inferType proof
      let fields := equality.getAppArgs
      let type ← whnf fields[0]!
      unless type.isConstOf ``Nat || type.isConstOf ``Bool do continue
      let proposition := mkAppN equality.getAppFn (fields.set! 0 type)
      let goal ← (← getMainGoal).assert (← mkFreshUserName `callObservation) proposition proof
      let (_, goal) ← goal.intro1
      replaceMainGoal [goal]

private structure Candidate where
  hint : Option (TSyntax `term) := none
  index : Option (TSyntax `term) := none
  decl : Name := .anonymous

private def candidates (registry : LabelExtension) (hints : Array Candidate := #[]) :
    TacticM (Array Candidate) := do
  let names := registry.getState (← getEnv)
  return hints ++ names.map fun decl => { decl := decl }

/-- Backtrack the entire attempt, including elaboration, premise proofs and
assignment of the enclosing budget. A successful call commits locally. -/
private def select? {α : Type} (choices : Array Candidate)
    (attempt : Candidate → TacticM α) : TacticM (Option α) := do
  for choice in choices do
    if let some result ← Tactic.tryCatchRestore
        (some <$> Tactic.withoutRecover (attempt choice)) (fun _ => pure none) then
      return some result
  return none

private structure Call where
  program : Lean.Expr
  fn : Lean.Expr
  args : Lean.Expr
  entry : Lean.Expr
  actual : Lean.Expr
  width : Lean.Expr
  limit : Lean.Expr
  depth : Lean.Expr

/-- Reduce evaluated operands before instantiating a certificate. A later
bound can then mention the observed scalar directly, without carrying the
source environment or simplifying arbitrary hypotheses. -/
private def normalizeArguments (actual : Lean.Expr) : MetaM Lean.Expr := do
  let mut rules : SimpTheorems := {}
  for name in #[``Language.Args.eval, ``Language.Atom.eval, ``Language.Prim.eval] do
    rules ← rules.addDeclToUnfold name
  for name in #[``Language.Env.cons_here, ``Language.Env.cons_there,
      ``Language.Env.head_cons, ``Language.Env.tail_cons, ``Language.Env.get_tail,
      ``Language.State.locals_cons, ``Language.State.locals_enter,
      ``Language.State.locals_restore] do
    rules ← rules.addConst name
  let context ← Simp.mkContext (simpTheorems := #[rules])
  return (← Meta.dsimp actual context).1

private def currentCall (statement entry : Lean.Expr) : TacticM Call := do
  let fields := (← instantiateMVars (← getMainTarget)).getAppArgs
  let args := statement.getAppArgs[4]!
  let locals ← mkAppM ``Language.State.locals #[entry]
  let actual ← normalizeArguments (← mkAppM ``Language.Args.eval #[args, locals])
  return ⟨fields[1]!, statement.getAppArgs[3]!, args, entry, actual,
    fields[2]!, fields[3]!, fields[4]!⟩

private def Candidate.term (choice : Candidate) : TacticM Lean.Expr := do
  match choice.hint with
  | some hint => Term.elabTermAndSynthesize hint none
  | none => mkConstWithFreshMVarLevels choice.decl

/-- Close the theorem's premises before selecting it. Assumptions may determine
parameters such as the mathematical array in a contents observation. -/
private def discharge (goal : MVarId) : TacticM Unit := do
  if ← goal.assumptionCore then return
  let remaining ← getGoals
  setGoals [goal]
  evalTactic (← `(tactic|
    first
    | rfl
    | trivial
    | exact Nat.two_pow_pos _
    | exact Nat.one_lt_two_pow (Nat.ne_of_gt (by assumption))))
  unless (← getUnsolvedGoals).isEmpty do failure
  setGoals remaining

private def provePremise (type : Lean.Expr) : TacticM Lean.Expr := do
  let proof ← mkFreshExprSyntheticOpaqueMVar type
  discharge proof.mvarId!
  instantiateMVars proof

private structure Selected where
  proof : Lean.Expr
  embedding : Embedding
  fn : Lean.Expr

/-- Only the candidate's parameters are flexible. In particular, an enclosing
uniform bound cannot be assigned while solving a theorem premise. -/
private def specialize (choice : Candidate) (call : Call) (cursor : Option Lean.Expr) :
    TacticM Selected := withNewMCtxDepth do
  let theoremTerm ← choice.term
  let (params, _, type) ← forallMetaTelescope (← instantiateMVars (← inferType theoremTerm))
  let type := type.consumeMData.headBeta.consumeMData
  let measured := cursor.isSome
  unless type.isAppOf (if measured then ``Ram.LanguageCompiler.ArenaMeasured
      else ``Ram.LanguageCompiler.FunctionArenaCostBound) do failure
  let fields := type.getAppArgs
  let some fn := bodyFunction? fields[if measured then 7 else 5]! | failure
  let source := fields[if measured then 1 else 2]!
  let some embedding ← findEmbedding? source call.program
      (fun proof => matchesFunction proof fn call.fn) | failure
  let pos := if measured then 2 else 8
  unless ← isDefEq fields[pos]! call.width do failure
  unless ← isDefEq fields[pos+1]! call.limit do failure
  unless ← isDefEq (mkNatSucc fields[pos+2]!) call.depth do failure
  if let some cursor := cursor then
    unless ← isDefEq fields[10]! cursor do failure
    let entry ← mkAppM ``Language.State.enter #[call.entry, call.actual]
    unless ← isDefEq fields[9]! entry do failure
  for param in params do
    if !(← param.mvarId!.isAssigned) && (← isProp (← inferType param)) then
      discharge param.mvarId!
  let proof ← instantiateMVars (mkAppN theoremTerm params)
  if proof.hasMVar then failure
  return ⟨proof, embedding, fn⟩

private structure Indexed extends Selected where
  index : Lean.Expr
  arguments : Lean.Expr
  allowed : Lean.Expr

private def indexed (choice : Candidate) (call : Call) : TacticM Indexed := do
  let selected ← specialize choice call none
  let fields := (← instantiateMVars (← inferType selected.proof)).headBeta.getAppArgs
  let index ← match choice.index with
    | some supplied => Term.elabTermAndSynthesize supplied (some fields[0]!)
    | none => rawIndex fields[0]! fields[6]! call.actual
  let arguments ← provePremise (← mkEq (mkApp fields[6]! index) call.actual)
  let heap ← mkAppM ``Language.State.heap #[call.entry]
  let allowed ← provePremise (mkApp2 fields[7]! index heap)
  return ⟨selected, index, arguments, allowed⟩

/-- An independent cost theorem can enrich this very measurement. Failure to
find a cost never turns into a readiness assumption. -/
private def withCost (proof : Lean.Expr) (call : Call) : TacticM Lean.Expr := do
  let bounded ← select? (← candidates costRegistry) fun choice => do
    let cost ← indexed choice call
    let args ← Term.exprToSyntax (← inferType cost.proof).headBeta.getAppArgs[6]!
    let index ← Term.exprToSyntax cost.index
    let allowed ← Term.exprToSyntax cost.allowed
    let bounded ← Term.exprToSyntax cost.proof
    let measured ← Term.exprToSyntax proof
    let result ← Term.elabTerm (← `(Ram.LanguageCompiler.ArenaMeasured.with_call_bound
      (args := $args) (x := $index) $measured $bounded $allowed)) none
    let result ← instantiateMVars result
    if result.hasMVar then failure
    return result
  return bounded.getD proof

private def measuredCertificate? (certificates : Array Candidate)
    (call : Call) (continuation cursor : Lean.Expr) : TacticM Bool := do
  let result ← select? certificates fun choice => do
    let selected ← specialize choice call (some cursor)
    let proof ← if choice.hint.isSome then pure selected.proof else withCost selected.proof call
    let certificate ← Term.exprToSyntax proof
    let embedding ← Term.exprToSyntax selected.embedding.proof
    let sourceFn ← Term.exprToSyntax selected.fn
    let args ← Term.exprToSyntax call.args
    let continuation ← Term.exprToSyntax continuation
    let entry ← Term.exprToSyntax call.entry
    evalTactic (← `(tactic|
      refine Ram.LanguageCompiler.ArenaMeasured.call_measured_imported
        $embedding (fn := $sourceFn) rfl
        (args := $args) (continuation := $continuation) (entry := $entry)
        ?_ $certificate ?_))
  return result.isSome

private partial def measured (certificates : Array Candidate) : TacticM Unit := do
  unless (← getGoals).isEmpty do
    withMainContext do
      let target := (← instantiateMVars (← getMainTarget)).consumeMData.headBeta.consumeMData
      if target.isForall then
        introduceMeasured
        measured certificates
      else if target.isAppOf ``Ram.LanguageCompiler.ArenaMeasured then
        let statement ← Ram.LanguageCompiler.Tactic.exposeStatement 7
        if statement.isAppOf ``Language.Stmt.call then
          normalizeCallEntry
          let target ← instantiateMVars (← getMainTarget)
          let statement ← Ram.LanguageCompiler.Tactic.exposeStatement 7
          let fields := statement.getAppArgs
          let call ← currentCall statement target.getAppArgs[9]!
          unless ← measuredCertificate? certificates call fields[5]! target.getAppArgs[10]! do
            evalTactic (← `(tactic| apply Ram.LanguageCompiler.ArenaMeasured.call_body))
          Ram.LanguageCompiler.Tactic.onGoals (measured certificates)
        else if #[``Language.Stmt.letPrim, ``Language.Stmt.ret, ``Language.Stmt.skip,
            ``Language.Stmt.assign, ``Language.Stmt.seq, ``Language.Stmt.ite,
            ``Language.Stmt.matchOption].any statement.isAppOf then
          Ram.LanguageCompiler.Arena.Tactic.stepWith (measured certificates)
          Ram.LanguageCompiler.Tactic.onGoals (measured certificates)
      else if target.isAppOf ``Exists then
        Tactic.tryCatchRestore (do
          evalTactic (← `(tactic| first | exact ⟨_, rfl⟩ | refine ⟨_, rfl, ?_⟩))
          measured certificates) fun _ => finishLeaves
      else if target.isAppOf ``And then
        evalTactic (← `(tactic| constructor))
        Ram.LanguageCompiler.Tactic.onGoals (measured certificates)
      else if target.isAppOf ``Ram.LanguageCompiler.EnvFits ||
          target.isAppOf ``Ram.LanguageCompiler.PrimFits ||
          target.isAppOf ``Ram.LanguageCompiler.ValueFits then
        Ram.LanguageCompiler.Tactic.normalizeSourceCoordinates
          #[``Ram.LanguageCompiler.EnvFits.cons_iff, ``Ram.LanguageCompiler.EnvFits.empty,
            ``Ram.LanguageCompiler.PrimFits, ``Ram.LanguageCompiler.ValueFits,
            ``and_true, ``true_and]
        evalTactic (← `(tactic|
          all_goals
            (repeat' apply And.intro) <;>
              first
              | with_reducible assumption
              | exact Nat.two_pow_pos _
              | exact Nat.one_lt_two_pow (Nat.ne_of_gt (by assumption))
              | skip))
      else
        Ram.LanguageCompiler.Tactic.normalizeSourceCoordinates
          #[``cast_eq, ``Language.Control.returned.injEq, ``exists_eq_left',
            ``exists_eq', ``Nat.add_zero, ``and_true, ``true_and]
        evalTactic (← `(tactic| all_goals try first | with_reducible assumption | rfl | trivial))

private def applyCostRule (rule : TSyntax `term) : TacticM Unit :=
  evalApplyLikeTactic (fun goal proof => do
    let generated ← goal.apply proof
    generated.filterM fun pending => pending.withContext do
      return !(← whnf (← pending.getType)).isConstOf ``Nat) rule.raw

private def costCertificate? (certificates : Array Candidate) (call : Call) :
    TacticM (Option (Embedding × Lean.Expr)) :=
  select? certificates fun choice => do
    let cost ← indexed choice call
    let proof ← Term.exprToSyntax cost.proof
    let embedding ← Term.exprToSyntax cost.embedding.proof
    let sourceFn ← Term.exprToSyntax cost.fn
    let index ← Term.exprToSyntax cost.index
    let args ← Term.exprToSyntax call.args
    let entry ← Term.exprToSyntax call.entry
    let arguments ← Term.exprToSyntax cost.arguments
    let allowed ← Term.exprToSyntax cost.allowed
    applyCostRule (← `(Ram.LanguageCompiler.StmtArenaCostBound.call_at_imported
      $embedding (fn := $sourceFn) (args := $args) (entry := $entry)
      $proof $index $arguments $allowed))
    return (cost.embedding, cost.fn)

/-- Treat a call price as an atom except for its nested body budget. In
particular, traversing a numerical goal never inspects a program's bodies. -/
private partial def costAtoms (expression : Lean.Expr) : Array Lean.Expr :=
  let expression := expression.consumeMData
  if expression.isAppOf ``Ram.LanguageCompiler.callCost then
    #[expression] ++ costAtoms expression.getAppArgs[3]!
  else match expression with
    | .app function argument => costAtoms function ++ costAtoms argument
    | .letE _ _ value body _ => costAtoms (body.instantiate1 value)
    | _ => #[]

/-- Specialize existing transport equations to the exact call atoms appearing
in this goal. Finite indices and table lengths select the possible identity
before its program aliases are checked. The resulting simp rules need no
default-transparency search through an entire numerical expression. -/
private def transportCosts (equations : Array Lean.Expr) : TacticM Unit :=
  withMainContext do
    let atoms := costAtoms (← instantiateMVars (← getMainTarget))
    let mut rules := #[]
    for atom in atoms do
      let fields := atom.getAppArgs
      let index ← mkAppM ``Fin.val #[fields[2]!]
      let size ← mkAppM ``List.length #[fields[0]!]
      for equation in equations do
        let proof := mkApp equation fields[3]!
        let type := (← instantiateMVars (← inferType proof)).headBeta
        let some (_, lhs, rhs) := type.eq? | continue
        unless lhs.isAppOf ``Ram.LanguageCompiler.callCost do continue
        let expected := lhs.getAppArgs
        let expectedIndex ← mkAppM ``Fin.val #[expected[2]!]
        let expectedSize ← mkAppM ``List.length #[expected[0]!]
        unless ← withNewMCtxDepth <| isDefEq index expectedIndex do continue
        unless ← withNewMCtxDepth <| isDefEq size expectedSize do continue
        unless ← withNewMCtxDepth <| isDefEq fields[1]! expected[1]! do continue
        let type ← mkEq atom rhs
        let type ← Term.exprToSyntax type
        let proof ← Term.exprToSyntax proof
        let name := mkIdent (← mkFreshUserName `wrapperExactCallCost)
        evalTactic (← `(tactic| have $name:ident : $type := $proof))
        rules := rules.push (← `(Lean.Parser.Tactic.simpLemma| $name:ident))
        break
    unless rules.isEmpty do
      evalTactic (← `(tactic|
        simp (config := { failIfUnchanged := false }) only [$rules,*]))

/-- Normalize only finite entry indices and source field widths. The lowered
function and its program remain opaque; no instruction list is evaluated. -/
private def normalizeCostMetadata : TacticM Unit := liftMetaTactic fun goal =>
  goal.withContext do
    let target ← instantiateMVars (← goal.getType)
    let target ← Meta.transform target (pre := fun expression => do
      if expression.isAppOf ``Ram.LanguageCompiler.fieldCount then
        return .done (← reduce expression)
      if expression.isAppOf ``Ram.LanguageCompiler.lowerFunc then
        let arguments := expression.getAppArgs
        let fn := arguments[2]!
        let value ← reduce (← mkAppM ``Fin.val #[fn])
        let bound ← reduce (← whnf (← inferType fn)).getAppArgs[0]!
        let fits ← mkAppM ``Fin.isLt #[fn]
        let fn ← mkAppOptM ``Fin.mk #[some bound, some value, some fits]
        return .done (mkAppN expression.getAppFn (arguments.set! 2 fn))
      return .continue)
    return [← goal.replaceTargetDefEq target]

private def finishCosts : TacticM Unit := do
  let numerical ← withMainContext do
    let target := (← instantiateMVars (← getMainTarget)).consumeMData.headBeta.consumeMData
    pure (target.isAppOf ``LE.le && target.getAppArgs[0]!.isConstOf ``Nat)
  unless numerical do finishLeaves
  unless (← getGoals).isEmpty do
    let (rules, equations) ← withMainContext do
      let mut rules := #[]
      let mut equations := #[]
      for declaration in ← getLCtx do
        if declaration.userName.toString.startsWith "wrapperCallCost" then
          let equation := mkFVar declaration.fvarId
          equations := equations.push equation
          let proof ← Term.exprToSyntax equation
          rules := rules.push (← `(Lean.Parser.Tactic.simpLemma| $proof:term))
      pure (rules, equations)
    evalTactic (← `(tactic|
      simp (config := { failIfUnchanged := false }) only
        [Complexity.Program.Packing.callBound, Complexity.Program.Packing.cost,
          Complexity.Program.Uncurry.callBound, Complexity.Program.Uncurry.projectionCost,
          Ram.LanguageCompiler.primCodeSize, $rules,*]))
    Ram.LanguageCompiler.Tactic.onGoals (transportCosts equations)
    unless (← getGoals).isEmpty do
      evalTactic (← `(tactic|
        simp (config := { failIfUnchanged := false }) only
          [Ram.LanguageCompiler.callCost, Ram.LocalCompiler.Function.callSteps_eq,
            Nat.add_assoc]))
    Ram.LanguageCompiler.Tactic.onGoals normalizeCostMetadata
    evalTactic (← `(tactic| all_goals try omega))

private partial def cost (certificates : Array Candidate)
    (used : IO.Ref (Array (Embedding × Lean.Expr))) : TacticM Unit := do
  unless (← getGoals).isEmpty do
    withMainContext do
      let target := (← instantiateMVars (← getMainTarget)).consumeMData.headBeta.consumeMData
      if target.isForall then
        evalTactic (← `(tactic| intro))
        cost certificates used
      else if target.isAppOf ``Ram.LanguageCompiler.StmtArenaCostBound then
        let statement ← Ram.LanguageCompiler.Tactic.exposeStatement 7
        if statement.isAppOf ``Language.Stmt.call then
          let call ← currentCall statement target.getAppArgs[8]!
          if let some selected ← costCertificate? certificates call then
            used.modify (·.push selected)
          else
            applyCostRule (← `(Ram.LanguageCompiler.StmtArenaCostBound.call_body))
          Ram.LanguageCompiler.Tactic.onGoals (cost certificates used)
        else if #[``Language.Stmt.letPrim, ``Language.Stmt.ret, ``Language.Stmt.skip,
            ``Language.Stmt.assign, ``Language.Stmt.seq, ``Language.Stmt.ite,
            ``Language.Stmt.matchOption].any statement.isAppOf then
          evalTactic (← `(tactic| ram_source_arena_cost))
          Ram.LanguageCompiler.Tactic.onGoals (cost certificates used)
      else
        finishCosts

/-- Compose actual wrapper bodies with supplied measured operations. Input
range hypotheses are projected once; genuine mathematical leaves remain goals. -/
syntax "program_wrapper_measured" "[" term,* "]" : tactic

/-- Expose fixed call charges in a measured step inequality. Each concrete
call contributes its variable count plus the charge computed from its own
compiled entry. A symbolic program or function index stays opaque. -/
elab "program_wrapper_steps" : tactic => withMainContext do
  let atoms := costAtoms (← instantiateMVars (← getMainTarget))
  let mut rules := #[]
  for atom in atoms do
    let fields := atom.getAppArgs
    let fixed := mkAppN atom.getAppFn (fields.set! 3 (mkNatLit 0))
    if fixed.hasFVar || fixed.hasExprMVar then continue
    let fee ← reduce fixed
    let .lit (.natVal charge) := fee | continue
    let proof ← mkAppM ``Ram.LanguageCompiler.callCost_eq_add
      #[fields[1]!, fields[2]!, fields[3]!]
    let type ← mkEq atom (← mkAppM ``HAdd.hAdd #[fields[3]!, toExpr charge])
    let name := mkIdent (← mkFreshUserName `wrapperCharge)
    let type ← Term.exprToSyntax type
    let proof ← Term.exprToSyntax proof
    evalTactic (← `(tactic| have $name:ident : $type := $proof))
    rules := rules.push (← `(Lean.Parser.Tactic.simpLemma| $name:ident))
  evalTactic (← `(tactic|
    simp (config := { failIfUnchanged := false }) only [$rules,*, Ram.LanguageCompiler.fieldCount]))

declare_syntax_cat wrapperCostCertificate
syntax term (&"at" term)? : wrapperCostCertificate

/-- Compose actual wrapper costs, retaining every call boundary. An optional
`at` supplies a mathematical index that cannot be read from source arguments. -/
syntax "program_wrapper_cost" "[" wrapperCostCertificate,* "]" : tactic

/-- Search active `[program_cost]` declarations at each call. -/
macro "program_wrapper_cost" : tactic => `(tactic| program_wrapper_cost [])

/-- Search active `[program_measured]` declarations at each call. -/
macro "program_wrapper_measured" : tactic => `(tactic| program_wrapper_measured [])

elab_rules : tactic
  | `(tactic| program_wrapper_measured [$certificates:term,*]) => focus do
      evalTactic (← `(tactic|
        simp (config := { failIfUnchanged := false }) only [Complexity.Program.args, cast_eq]))
      inputRanges
      measured (← candidates measuredRegistry
        (certificates.getElems.map fun hint => { hint := some hint }))
  | `(tactic| program_wrapper_cost [$certificates:wrapperCostCertificate,*]) => focus do
      let parsed ← certificates.getElems.mapM fun certificate => do
        match certificate with
        | `(wrapperCostCertificate| $proof:term at $index:term) =>
            pure ({ hint := some proof, index := some index } : Candidate)
        | `(wrapperCostCertificate| $proof:term) => pure ({ hint := some proof } : Candidate)
        | _ => throwUnsupportedSyntax
      let parsed ← candidates costRegistry parsed
      let inferBound ← withMainContext do
        let target := (← instantiateMVars (← getMainTarget)).consumeMData.headBeta.consumeMData
        unless target.isAppOf ``Ram.LanguageCompiler.StmtArenaCostBound do
          throwError "program_wrapper_cost expects a statement cost goal"
        return target.getAppArgs.back!.isMVar
      -- Transport only the prices actually selected by this invocation. The
      -- comparison is a sibling goal of the structural proof, outside its binders.
      let used ← IO.mkRef #[]
      if inferBound then
        cost parsed used
      else
        applyCostRule (← `(Ram.LanguageCompiler.StmtArenaCostBound.mono))
        let [body, budget] ← getUnsolvedGoals | throwError "expected a body and budget"
        setGoals [body]
        cost parsed used
        let remaining ← getUnsolvedGoals
        setGoals [budget]
        withMainContext do
          for (embedding, fn) in ← used.get do
            recordCosts embedding fn
        finishCosts
        setGoals (remaining ++ (← getUnsolvedGoals))

end Complexity.Program.WrapperTactic

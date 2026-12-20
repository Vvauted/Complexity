/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Computability.Ram.Compiler.Language.Arena.Measured.Return
import Complexity.Computability.Ram.Compiler.Language.Arena.Measured.Buffer
import Complexity.Computability.Ram.Compiler.Language.Arena.Measured.ReturnCall
import Complexity.Computability.Ram.Compiler.Language.Arena.Measured.FixedCallSeq
import Complexity.Computability.Ram.Compiler.Language.Arena.Measured.Depth
import Complexity.Computability.Ram.Compiler.Language.Tactic
import Complexity.Language.Heap.Frame

/-!
# Composing measured return prices

A conditional takes the larger path bound, including the actual cost
of each jump. A successful read retains its value and does not consume
arena space. Bindings and returns use the compiler's field widths.
-/

namespace Ram.LanguageCompiler

/-- The trampoline has at least one local and its return address, even at
depth zero. This supplies the literal 2 without reducing the whole code. -/
theorem FunctionArenaLaunch.two_lt_wordBound {signatures : List Complexity.Language.Signature}
    {program : Complexity.Language.Program signatures} {fn : Fin signatures.length}
    {w limit depth cursor : Nat} {placement : Nat → Word w} {args heap entry}
    (launch : FunctionArenaLaunch program fn depth limit placement args heap cursor entry) :
    2 < 2 ^ w := by
  have room := launch.stackCapacity
  rw [Nat.succ_mul, ABI.frameSize] at room
  have := one_le_programControl program
  omega

end Ram.LanguageCompiler

namespace Ram.LanguageCompiler.ArenaReturns

open Complexity.Language

variable {signatures : List Signature} {program : Complexity.Language.Program signatures}
  {Γ : List Ty} {result : Ty} {entry : Complexity.Language.State Γ}
  {w limit depth cursor last bound : Nat}

/-- Enlarge only the price of this return. -/
theorem mono {stmt : Complexity.Language.Stmt signatures Γ result} {larger : Nat}
    (measured : ArenaReturns program w limit depth stmt entry cursor last bound)
    (room : bound ≤ larger) :
    ArenaReturns program w limit depth stmt entry cursor last larger := by
  refine measured.mono_post ?_
  rintro _ _ _ _ ⟨v, rfl, rfl, le⟩
  exact ⟨v, rfl, rfl, le.trans room⟩

/-- Return the selected fields and preserve the current cursor. -/
theorem ret {value : Atom Γ result} (fits : ValueFits w (value.eval entry.locals)) :
    ArenaReturns program w limit depth (.ret value) entry cursor cursor
      (2 * fieldCount result + 2) :=
  ArenaMeasured.ret fits ⟨_, rfl, rfl, Nat.le_refl _⟩

/-- The larger branch envelope suffices. Each branch sees its own
decision and can use that fact for its input and resource obligations. -/
theorem branch {condition : Atom Γ .bool} {yes no : Complexity.Language.Stmt signatures Γ result}
    {left right : Nat}
    (yesRun : condition.eval entry.locals = true →
      ArenaReturns program w limit depth yes entry cursor last left)
    (noRun : condition.eval entry.locals = false →
      ArenaReturns program w limit depth no entry cursor last right) :
    ArenaReturns program w limit depth (.ite condition yes no) entry cursor last
      (max (left + 3) (right + 2)) := by
  apply ArenaMeasured.ite
  · intro selected
    refine (yesRun selected).mono_post ?_
    rintro _ _ _ _ ⟨v, rfl, rfl, le⟩
    exact ⟨v, rfl, rfl, by omega⟩
  · intro selected
    refine (noRun selected).mono_post ?_
    rintro _ _ _ _ ⟨v, rfl, rfl, le⟩
    exact ⟨v, rfl, rfl, by omega⟩

/-- The successful read and the descriptor range imply the index fits.
The caller still supplies the loaded value's word bound. -/
theorem read {kind : CellTy} {buffer : Atom Γ (.buffer kind)} {index : Atom Γ .nat}
    {next : Complexity.Language.Stmt signatures (kind.toTy :: Γ) result}
    {value : CellValue kind}
    (loaded : entry.heap.read (buffer.eval entry.locals) (index.eval entry.locals) = .ok value)
    (bufferFits : ValueFits w (buffer.eval entry.locals))
    (fits : ValueFits w (kind.toValue value))
    (body : ArenaReturns program w limit depth next
      (Complexity.Language.State.cons (kind.toValue value) entry) cursor last bound) :
    ArenaReturns program w limit depth (.read buffer index next) entry cursor last
      (readCodeSize + bound) := by
  obtain ⟨_, _, _, indexLt, _⟩ := Heap.read_eq_ok_iff.mp loaded
  refine ArenaMeasured.read loaded bufferFits (indexLt.trans bufferFits) fits (body.mono_post ?_)
  rintro _ _ _ _ ⟨v, rfl, rfl, le⟩
  exact ⟨v, rfl, rfl, Nat.add_le_add_left le _⟩

/-- Call a child using any smaller certified depth. Both sequential siblings
may use the same stack slots once the earlier call has returned. -/
theorem call_at
    {fn : Fin signatures.length}
    {args : Args Γ signatures[fn].params}
    {continuation : Complexity.Language.Stmt signatures (signatures[fn].result :: Γ) result}
    {available next final calleeBound tailBound : Nat}
    {pre : Env signatures[fn].params → Heap → Prop}
    {post : Env signatures[fn].params → Heap → Value signatures[fn].result → Heap → Prop}
    (callee : ArenaReturns program w limit depth (program.body fn)
      ⟨args.eval entry.locals, entry.heap⟩ cursor next calleeBound)
    (specification : FunctionTotal program fn pre post)
    (input : pre (args.eval entry.locals) entry.heap)
    (arguments : EnvFits w (args.eval entry.locals))
    (room : depth + 1 ≤ available)
    (tail : ∀ value heap, post (args.eval entry.locals) entry.heap value heap →
      ValueFits w value → ArenaReturns program w limit available continuation
        (Complexity.Language.State.cons value ⟨entry.locals, heap⟩) next final tailBound) :
    ArenaReturns program w limit available (.call fn args continuation)
      entry cursor final (callCost program fn (calleeBound + 2) + tailBound) := by
  cases available with
  | zero => omega
  | succ available =>
    exact ArenaReturns.call (callee.mono_depth (Nat.le_of_succ_le_succ room))
      specification input arguments tail

end Ram.LanguageCompiler.ArenaReturns

namespace Ram.LanguageCompiler.Tactic

open Lean Meta Elab Tactic

/-- Prices are assigned by subsequent return rules. Keep unsolved
propositions visible and let the elaborator check all inferred charges. -/
private def priceRule (rule : TSyntax `term) : TacticM Unit :=
  evalApplyLikeTactic (fun goal proof => do
    let pending ← goal.apply proof
    pending.filterM fun g => g.withContext do
      return !(← whnf (← g.getType)).isConstOf ``Nat) rule.raw

/-- Prepare the same global coordinate reductions for both successors.
No local assumptions or arithmetic procedure are included. -/
private def guardRules : TacticM MkSimpContextResult := withMainContext do
  let rules := sourceCoordinateRules ++ #[``decide_eq_true_eq, ``decide_eq_false_iff_not]
  let names ← rules.mapM fun rule => `(Lean.Parser.Tactic.simpLemma| $(mkCIdent rule):ident)
  let stx ← `(tactic| simp only [$names,*])
  mkSimpContext stx false

/-- Keep the original path condition and add its simplification as a
local fact. Even a guard simplifying to False should not assign or
discard a price hole on the unreachable path. -/
private def observeGuard (rules : MkSimpContextResult) : TacticM Unit := withMainContext do
  let (id, next) ← (← getMainGoal).intro1P
  replaceMainGoal [next]
  next.withContext do
    let type ← instantiateMVars (← id.getType)
    if type.hasExprMVar then return
    let (result, _) ← Meta.simp type rules.ctx rules.simprocs
    if result.expr == type || result.expr.isConstOf ``True then return
    let proof ← result.mkEqMP (mkFVar id)
    let (_, goal) ← next.note (← mkFreshUserName `branchFact) proof (some result.expr)
    replaceMainGoal [goal]

/-- Follow pure bindings and branch decisions up to the next effect.
Leave arbitrary calls and memory accesses to their own certificates. -/
private partial def returnStep (stopAtEffect : Bool)
    (rules : Option MkSimpContextResult) : TacticM Unit := withMainContext do
  let target := (← instantiateMVars (← getMainTarget)).consumeMData.headBeta.consumeMData
  if target.isForall then
    evalTactic (← `(tactic| intro))
    returnStep stopAtEffect rules
  else if target.isAppOf ``Ram.LanguageCompiler.ArenaReturns then
    let stmt ← exposeStatement 7
    if stmt.isAppOf ``Complexity.Language.Stmt.letPrim then
      priceRule (← `(Ram.LanguageCompiler.ArenaReturns.letPrim))
    else if stmt.isAppOf ``Complexity.Language.Stmt.ite then
      priceRule (← `(Ram.LanguageCompiler.ArenaReturns.branch))
      if let some ctx := rules then onGoals (observeGuard ctx)
    else if stmt.isAppOf ``Complexity.Language.Stmt.ret then
      priceRule (← `(Ram.LanguageCompiler.ArenaReturns.ret))
    else
      if stopAtEffect then return
      normalizeValues
      evalTactic (← `(tactic| all_goals
        simp (config := { failIfUnchanged := false }) only [decide_eq_false_iff_not] at *))
      return
    onGoals (returnStep stopAtEffect rules)
  else if ← isProp target then
    normalizeValues
    evalTactic (← `(tactic| all_goals try omega))

/-- Compose pure return steps without unfolding an effect's
`ArenaReturns` judgment into its measured postcondition. This keeps
the result suitable for the next typed invocation or access rule. -/
def returnToEffect : TacticM Unit := returnStep true none

/-- Also derive a source-level observation at each new branch. -/
def returnToEffectWithGuards : TacticM Unit := do
  returnStep true (some (← guardRules))

/-- Normalize generated value coordinates and solve arithmetic range goals. -/
private def solveRanges : TacticM Unit := do
  normalizeValues
  evalTactic (← `(tactic| all_goals (repeat' apply And.intro) <;> first | assumption | omega | skip))

/-- Apply the selected measured call and its source specification.
Leave the actual source precondition and the continuation, plus any
unsolved ranges and depth obligations. -/
elab "arena_invoke" " using " measured:term:max ", " specification:term:max : tactic =>
  focus do
    priceRule (← `(Ram.LanguageCompiler.ArenaReturns.call_at))
    evalTactic (← `(tactic| exact $measured))
    evalTactic (← `(tactic| exact $specification))
    onGoals do
      let target := (← instantiateMVars (← getMainTarget)).consumeMData.headBeta.consumeMData
      unless target.isForall do
        solveRanges

/-- Invoke a fixed-placement operation through its actual imported slot.
Supply realizability, totality and its full function charge in that order.
A standalone call additionally pays for sequencing. The remaining
continuation receives the callee's postcondition on the actual heap. -/
elab "arena_invoke_fixed" " using " feasible:term:max ", " total:term:max ", "
    price:term:max " via " embedding:term:max : tactic => focus do
  let target := (← instantiateMVars (← getMainTarget)).consumeMData.headBeta.consumeMData
  unless target.isAppOf ``Ram.LanguageCompiler.ArenaReturns do
    throwError "arena_invoke_fixed expects a measured return"
  let stmt ← exposeStatement 7
  if stmt.isAppOf ``Complexity.Language.Stmt.call then
    priceRule (← `(Ram.LanguageCompiler.ArenaReturns.call_fixed_imported
      $embedding _ $feasible $total $price))
  else if stmt.isAppOf ``Complexity.Language.Stmt.seq then
    priceRule (← `(Ram.LanguageCompiler.ArenaReturns.call_fixed_seq_imported
      $embedding _ $feasible $total $price))
  else
    throwError "arena_invoke_fixed expects a call or a standalone call followed by a statement"
  onGoals do
    let obligation := (← instantiateMVars (← getMainTarget)).consumeMData.headBeta.consumeMData
    unless obligation.isForall do
      solveRanges

/-- Infer the price of a returning block under an open bound. Stop at
effects and expose remaining word-range obligations as ordinary goals. -/
elab "arena_return_step" : tactic => focus do
  unless (← instantiateMVars (← getMainTarget)).consumeMData.isAppOf
      ``Ram.LanguageCompiler.ArenaReturns do
    throwError "arena_return_step expects ArenaReturns with a price to infer"
  returnStep false none

end Ram.LanguageCompiler.Tactic

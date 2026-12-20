/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Computability.Ram.Compiler.Language.ArgumentTactic
import Complexity.Computability.Ram.Compiler.Language.Heap.ViewRange
import Complexity.Language.Heap.Frame

/-!
# Launching a function with represented views

`ram_launch capacity, memory using [legal i hi, fits i hi]` checks the
capacity and heap representation against the current `FunctionLaunch`.
For each local or supplied view observation on that heap it derives the
descriptor length bound, including for slices with a nonzero offset.
Contents also relate a model array's size to the descriptor length. A
successful read gives a legal input index and a word-sized value. It
does not establish that this value can be used as a subsequent index.

`ram_arguments` handles the argument tuple and arithmetic. Missing ranges
remain separate goals in the original context. Establishing the source
precondition, including any required index or separation conditions, is
a separate obligation.
-/

namespace Ram.LanguageCompiler.LaunchTactic

open Lean Meta Elab Tactic

/-- The constructor supplies the exact expected types for both proofs.
Retain the elaborated terms so that proof scripts run only once. -/
private def launchFields (capacity memory : TSyntax `term) :
    TacticM (Lean.Expr × Lean.Expr × Lean.Expr) := do
  evalTactic (← `(tactic| refine FunctionLaunch.mk ?_ ?_ ?_))
  let [cap, args, mem] ← getUnsolvedGoals
    | throwError "ram_launch expected a FunctionLaunch goal"
  setGoals [cap, mem, args]
  evalTactic (← `(tactic| exact $capacity))
  evalTactic (← `(tactic| exact $memory))
  let_expr HeapRep _ _ _ heap _ := ← instantiateMVars (← mem.getType)
    | throwError "ram_launch expected a represented heap"
  return (← instantiateMVars (mkMVar cap), ← instantiateMVars (mkMVar mem), heap)

open Complexity.Language in
private theorem readRanges {signatures : List Signature}
    {program : Complexity.Language.Program signatures} {fn : Fin signatures.length}
    {w depth limit : Nat} {placement : Nat → Word w} {heap : Heap} {entry : Source.State w}
    {kind : CellTy} {view : Buffer kind} {i : Nat} {value : CellValue kind}
    (capacity : FunctionCapacity program fn w depth limit)
    (memory : HeapRep placement limit heap entry) (loaded : heap.read view i = .ok value) :
    view.length < 2 ^ w ∧ i < view.length ∧ cellToNat value < 2 ^ w := by
  obtain ⟨values, found, extent, bound, _⟩ := Heap.read_eq_ok_iff.mp loaded
  have valid : view.Valid heap := ⟨values, found, extent⟩
  exact ⟨memory.view_length_lt valid capacity, bound, (memory.read loaded).2.2⟩

/-- Arithmetic may treat a descriptor projection and its literal length as
different atoms. Keep both forms of the checked bound when they differ. -/
private def lengthFacts (bound : Lean.Expr) : MetaM (Array Lean.Expr) := do
  let type ← inferType bound
  let_expr LT.lt _ _ length limit := type | return #[bound]
  let reduced ← withReducible (whnf length)
  if reduced == length then return #[bound]
  return #[bound, ← mkExpectedTypeHint bound (← mkAppM ``LT.lt #[reduced, limit])]

/-- Inspect just the head of an observation. Heap matching cannot instantiate
unknowns in the caller's goals. -/
private def viewFacts (capacity memory heap proof : Lean.Expr) : MetaM (Array Lean.Expr) := do
  let type := (← instantiateMVars (← inferType proof)).consumeMData.headBeta
  let matchesHeap := fun h => withNewMCtxDepth <| withReducible (isDefEq h heap)
  if type.isAppOf ``Eq then
    let_expr Eq _ lhs rhs := type | return #[]
    let_expr Complexity.Language.Heap.read h _ _ _ := lhs | return #[]
    unless rhs.isAppOf ``Except.ok && (← matchesHeap h) do return #[]
    let ranges ← mkAppM ``readRanges #[capacity, memory, proof]
    let cells ← mkAppM ``And.right #[ranges]
    let lengths ← lengthFacts (← mkAppM ``And.left #[ranges])
    return lengths ++ #[← mkAppM ``And.left #[cells],
      ← mkAppM ``And.right #[cells]]
  let_expr Complexity.Language.Buffer.Contents _ _ h _ := type | do
    let_expr Complexity.Language.Buffer.Valid _ _ h := type | return #[]
    unless ← matchesHeap h do return #[]
    return ← lengthFacts (← mkAppM ``HeapRep.view_length_lt #[memory, proof, capacity])
  unless ← matchesHeap h do return #[]
  let valid ← mkAppM ``Complexity.Language.Buffer.Contents.valid #[proof]
  let lengths ← lengthFacts (← mkAppM ``HeapRep.view_length_lt #[memory, valid, capacity])
  return lengths.push (← mkAppM ``Complexity.Language.Buffer.Contents.size_eq #[proof])

/-- Introduce only checked propositions. All temporary declarations are
removed from any range goals left to the caller. -/
private def ranges (facts : Array Lean.Expr) : TacticM Unit := do
  let mut locals := #[]
  for proof in facts do
    let id ← withMainContext do
      let name ← mkFreshUserName `launchFact
      let goal ← (← getMainGoal).assert name (← inferType proof) proof
      let (id, goal) ← goal.intro name
      replaceMainGoal [goal]
      pure id
    locals := locals.push id
  evalTactic (← `(tactic| ram_arguments))
  let pending ← (← getUnsolvedGoals).mapM fun goal => do
    let mut remaining := goal
    for id in locals.reverse do
      remaining ← remaining.clear id
    return remaining
  setGoals pending

private def launch (capacity memory : TSyntax `term) (extra : Array (TSyntax `term)) :
    TacticM Unit := Term.withoutErrToSorry <| withoutRecover <| focus do
  let (cap, mem, heap) ← launchFields capacity memory
  let facts ← withMainContext do
    let mut facts := #[← mkAppM ``FunctionCapacity.positive #[cap]]
    for decl in ← getLCtx do
      unless decl.isImplementationDetail do
        facts := facts ++ (← viewFacts cap mem heap decl.toExpr)
    for term in extra do
      let proof ← instantiateMVars (← Tactic.elabTerm term none)
      if proof.hasExprMVar then
        throwErrorAt term "ram_launch expected fully specified evidence"
      unless ← isProp (← inferType proof) do
        throwErrorAt term "ram_launch expected a proof"
      facts := (facts.push proof) ++ (← viewFacts cap mem heap proof)
    pure facts
  ranges facts

/-- Construct a fixed-placement launch using represented views and optional
range evidence. Unproved argument ranges remain as ordinary goals. -/
syntax (name := ramLaunch) "ram_launch " term ", " term (" using " "[" term,* "]")? : tactic

elab_rules : tactic
  | `(tactic| ram_launch $capacity, $memory $[using [$facts,*]]?) =>
    launch capacity memory (facts.map (·.getElems) |>.getD #[])

end Ram.LanguageCompiler.LaunchTactic

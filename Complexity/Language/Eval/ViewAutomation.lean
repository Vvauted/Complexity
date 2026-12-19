/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Language.Eval.PureCallStep
import Complexity.Language.Eval.ViewStep
import Complexity.Language.Eval.Verification
import Complexity.Language.Heap.CellUpdate
import Std.Tactic.Do

/-!
# Follow verified array operations in a source triple

`mvcgen_views [spec]` uses the ordinary `mvcgen` rules for array reads and
writes. It supplies an observed array and a proved index, and can consume
an unchanged-heap call contract. A write keeps its actual equation and
introduces both the updated contents and a single-cell frame. The tactic
leaves the residual mathematical postcondition or the first unsupported
verification condition for the author.
-/

namespace Complexity.Language

/-- Retain the real write and expose the corresponding frame at the new
heap. Any subsequent read has to use evidence valid at this heap. -/
private theorem afterWrite {kind : CellTy} {xs : Buffer kind} {heap : Heap}
    {a : Array (CellValue kind)} {i : Nat} {hi : i < a.size} {value : CellValue kind}
    {K : Heap → Prop} (seen : xs.Contents heap a)
    (next : ∀ finish, heap.write xs i value = .ok finish →
      xs.Contents finish (a.set i value hi) → xs.CellUpdate heap finish a i hi value →
      K finish) :
    ∀ finish, heap.write xs i value = .ok finish →
      xs.Contents finish (a.set i value hi) → K finish :=
  fun finish written updated => next finish written updated (.of_write seen written)

open Lean Elab Tactic

/-- Eliminate only a new heap initialized by this invocation of `mvcgen`.
Local function specifications may be reintroduced after that equality. -/
private def initialHeap (before : LocalContext) (goal : MVarId) : TacticM MVarId :=
  goal.withContext do
    for decl in ← getLCtx do
      let some (ty, lhs, _) := decl.type.eq? | continue
      unless ty.isConstOf ``Heap && lhs.isFVar && !before.contains lhs.fvarId! do continue
      if let some (_, next) ← Meta.substCore? goal decl.fvarId then return next
    return goal

/-- Run with local call specifications, e.g. `mvcgen_views [choose]`.
Unproved access and effect premises remain visible. -/
syntax "mvcgen_views" ("[" ident,* "]")? : tactic

private def runViews (ids : Array Ident) : TacticM Unit := focus do
  let specs ← ids.mapM fun id => `(Lean.Parser.Tactic.simpLemma| $id:ident)
  let run ← `(tactic| mvcgen [$specs,*])
  let before ← (← getMainGoal).withContext getLCtx
  evalTactic run
  setGoals (← (← getGoals).mapM (initialHeap before))
  evalTactic (← `(tactic| (
    repeat' (
      first
      | view_access
        try
          refine afterWrite ?_ ?_
          · assumption
          intro finish written updated update
      | view_pure_call
      $run:tactic)
    all_goals try simp only [Array.getElem_set_self])))

elab_rules : tactic
  | `(tactic| mvcgen_views) => runViews #[]
  | `(tactic| mvcgen_views [$ids:ident,*]) => runViews ids.getElems

end Complexity.Language

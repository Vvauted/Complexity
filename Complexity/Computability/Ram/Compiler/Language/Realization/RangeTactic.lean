/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Computability.Ram.Compiler.Language.Linking.Range
import Lean.Elab.Tactic.Conv

/-!
# Checking every body of a range-preserving source program

`ram_source_ranges` proves the function-table premise of
`RealizedExec.exists_of_exec`. It splits the actual finite index type and exposes
each selected statement. Calls require bounded arguments and a range-preserving
continuation. The callee has its own slot, even in a recursive program.
-/

namespace Ram.LanguageCompiler.RangeTactic

open Lean Elab Tactic

/-- Expose just the selected source statement, then use the defining equations
of the fragment. Only literal bounds should remain in a supported body. -/
def splitBody (slot : Nat) : TacticM Unit := focus do
  evalTactic (← `(tactic| conv => arg 2; whnf))
  evalTactic (← `(tactic|
    simp (config := { failIfUnchanged := false }) only
      [RangePreserving.renameCalls_iff, RangePreserving.callOfEq_iff,
        RangePreserving, PrimBounded, ArgsBounded, AtomBounded, Bool.false_eq_true,
        ↓reduceIte, Nat.two_pow_pos, true_and, and_true, false_and, and_false] <;>
      (repeat' apply And.intro) <;> try exact True.intro))
  for goal in ← getUnsolvedGoals do
    let target := (← instantiateMVars (← goal.getType)).consumeMData
    unless target.isAppOf ``LT.lt do
      throwError "ram_source_ranges: unsupported syntax in function slot {slot}\n{target}"

/-- Check the literal bounds at the requested width, using local facts if needed. -/
def checkBody (slot : Nat) : TacticM Unit := focus do
  splitBody slot
  for goal in ← getUnsolvedGoals do
    evalTactic (← `(tactic|
      first
        | assumption
        | exact Nat.one_lt_two_pow (Nat.ne_of_gt (by assumption))
        | decide
        | skip))
    unless ← goal.isAssigned do
      let target ← instantiateMVars (← goal.getType)
      throwError "ram_source_ranges: unproved literal bound in function slot {slot}\n{target}"

/-- Prove `∀ fn, RangePreserving w (program.body fn)` for a concrete source
table. Literal bounds can be supplied as local hypotheses. -/
elab "ram_source_ranges" : tactic => focus do
  let target := (← instantiateMVars (← getMainTarget)).consumeMData
  unless target.isForall && target.bindingDomain!.isAppOf ``Fin &&
      target.bindingBody!.isAppOf ``RangePreserving do
    throwError "expected ∀ fn, RangePreserving w (program.body fn)"
  -- Keep the tail quantified. Its type determines whether another slot exists.
  let mut slot := 0
  repeat
    evalTactic (← `(tactic| first | exact fun i => Fin.elim0 i | refine Fin.cases ?_ ?_))
    if (← getUnsolvedGoals).isEmpty then break
    checkBody slot
    slot := slot + 1

end Ram.LanguageCompiler.RangeTactic

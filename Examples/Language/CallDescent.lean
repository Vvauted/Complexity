/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Language.Syntax
import Complexity.Language.Eval.Simp
import Complexity.Language.Verification.CallDescent

/-!
# Reusing a smaller call and its postcondition

The recursive call copies the predecessor. Its contract identifies both
the returned number and the heap used by the parent's continuation.
-/

namespace Complexity.Language.Examples.CallDescent

source_program Steps where
  def copy (n : Nat) : Nat := do
    if n == 0 then
      return 0
    else
      let k ← copy (n - 1)
      return k + 1

/-- Each index selects the call on that number, with any initial heap. -/
theorem copy_total : ∀ n : Nat, FunctionTotal Steps.program Steps.copyId
    (fun args _ => args = Steps.copy_args n)
    (fun _ h v f => v = n ∧ f = h) := by
  refine FunctionTotal.verify_evidence (fun _ : Nat => Steps.copyId)
    (fun n args _ => args = Steps.copy_args n)
    (fun n _ h v f => v = n ∧ f = h) Nat.lt_wfRel.wf ?_
  rintro n ih _ h rfl
  refine ⟨n, h, ⟨?_⟩, rfl, rfl⟩
  change Steps.copy n h = Part.some (.ok n, h)
  rw [Steps.copy_eq]
  cases n with
  | zero => simp [source_eval]
  | succ n =>
    -- Neither a nondecreasing index nor the parent's arguments justify the child.
    fail_if_success have bad := ih (n + 1) (Nat.lt_succ_self n)
    fail_if_success have bad := ih n (Nat.lt_succ_self n) (Steps.copy_args (n + 1)) h rfl
    obtain ⟨v, f, ce, hv, hf⟩ := ih n (Nat.lt_succ_self n) (Steps.copy_args n) h rfl
    subst v f
    have child : Steps.copy n h = Part.some (.ok n, h) := ce.success
    simp [source_eval, child]

-- Even at the right index, projecting the contract requires its domain proof.
example {n v : Nat} {h f : Heap} (success : Steps.copy n h = Part.some (.ok v, f)) :
    v = n ∧ f = h := by
  have call : CallEvidence Steps.program Steps.copyId (Steps.copy_args n) h v f := ⟨success⟩
  fail_if_success exact call.post (copy_total n)
  exact call.post (copy_total n) rfl

end Complexity.Language.Examples.CallDescent

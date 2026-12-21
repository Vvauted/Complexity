/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Language.Verification.CallEvidence
import Complexity.Language.Verification.Recursion

/-!
# Total source contracts from successful calls

Use a mathematical index to select a function and its domain. At a smaller
index the induction hypothesis supplies both a successful call and its
postcondition at the same returned value and heap. The caller still proves
the decrease, the child's precondition and its own successful invocation.
-/

universe u

namespace Complexity.Language.FunctionTotal

variable {signatures : List Signature} {program : Program signatures}

/-- Prove a contract by producing evidence and facts for every admitted entry. -/
theorem of_evidence {fn : Fin signatures.length}
    {pre : Env signatures[fn].params → Heap → Prop}
    {post : Env signatures[fn].params → Heap → Value signatures[fn].result → Heap → Prop}
    (prove : ∀ args h, pre args h →
      ∃ v f, CallEvidence program fn args h v f ∧ post args h v f) :
    FunctionTotal program fn pre post := by
  apply FunctionTotal.iff_eval.mpr
  intro args h input
  obtain ⟨v, f, call, facts⟩ := prove args h input
  exact ⟨v, f, call.success, facts⟩

/-- Well-founded verification with concrete calls at each smaller index.
The input heap is chosen at the point of use, so the first child's final
heap may be the next child's initial heap. -/
theorem verify_evidence {Arg : Type u} (fn : Arg → Fin signatures.length)
    (pre : (arg : Arg) → Env signatures[fn arg].params → Heap → Prop)
    (post : (arg : Arg) → Env signatures[fn arg].params → Heap →
      Value signatures[fn arg].result → Heap → Prop)
    {r : Arg → Arg → Prop} (wf : WellFounded r)
    (step : ∀ arg,
      (∀ smaller, r smaller arg → ∀ args h, pre smaller args h →
        ∃ v f, CallEvidence program (fn smaller) args h v f ∧ post smaller args h v f) →
      ∀ args h, pre arg args h →
        ∃ v f, CallEvidence program (fn arg) args h v f ∧ post arg args h v f) :
    ∀ arg, FunctionTotal program (fn arg) (pre arg) (post arg) := by
  apply verify_wellFounded fn pre post wf
  intro arg ih
  have current : FunctionTotal program (fn arg) (pre arg) (post arg) :=
    of_evidence (step arg fun smaller lt => (ih smaller lt).evidence)
  exact current.wp

end Complexity.Language.FunctionTotal

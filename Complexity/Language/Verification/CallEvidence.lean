/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Language.Eval.Pointwise

/-!
# Evidence for one successful source call

The arguments, both heaps and the returned value identify one invocation.
Its success can be used as an exact callable contract. A more general
contract contributes its postcondition when the actual input satisfies
its domain. Neither operation requires a resource budget.
-/

namespace Complexity.Language

/-- One successful invocation of the selected source function. -/
structure CallEvidence {signatures : List Signature}
    (pg : Program signatures) (fn : Fin signatures.length)
    (args : Env (signatures.get fn).params) (h : Heap) (v : Value (signatures.get fn).result)
    (f : Heap) : Prop where
  success : pg.eval fn args h = Part.some (.ok v, f)

variable {signatures : List Signature} {pg : Program signatures} {fn : Fin signatures.length}
    {args : Env signatures[fn].params} {h f : Heap} {v : Value signatures[fn].result}
    {pre : Env signatures[fn].params → Heap → Prop}
    {spec : Env signatures[fn].params → Heap → Value signatures[fn].result → Heap → Prop}

/-- Recover the actual returning execution, including the callee's final locals. -/
theorem CallEvidence.body (ce : CallEvidence pg fn args h v f) :
    ∃ finish, Exec pg (pg.body fn) ⟨args, h⟩ finish (.returned v) ∧ finish.heap = f :=
  Program.eval_eq_ok_iff.mp ce.success

/-- A callable contract restricted to exactly the witnessed arguments and initial heap. -/
theorem CallEvidence.total (ce : CallEvidence pg fn args h v f) :
    FunctionTotal pg fn (fun actual initial => actual = args ∧ initial = h)
      (fun _ _ result final => result = v ∧ final = f) :=
  FunctionTotal.of_eval_at ce.success

/-- Project a proved contract at the actual result and heap, given its input domain. -/
theorem CallEvidence.post (ce : CallEvidence pg fn args h v f)
    (total : FunctionTotal pg fn pre spec) (input : pre args h) : spec args h v f := by
  obtain ⟨_, run, rfl⟩ := ce.body
  exact total.postcondition input run

/-- A total contract produces both the successful invocation and its mathematical facts. -/
theorem FunctionTotal.evidence (total : FunctionTotal pg fn pre spec)
    (args : Env signatures[fn].params) (h : Heap) (input : pre args h) :
    ∃ v f, CallEvidence pg fn args h v f ∧ spec args h v f := by
  obtain ⟨v, f, success, facts⟩ := total.eval_spec input
  exact ⟨v, f, ⟨success⟩, facts⟩

end Complexity.Language

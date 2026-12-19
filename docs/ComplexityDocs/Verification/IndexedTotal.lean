/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Program.IndexedTotal
import Complexity.Program.Input

/-!
# Publishing a contract indexed by the input

Use `Correct.of_functionTotalAt` when a source proof takes the mathematical
input as a parameter. The first callback receives legality and the fixed
input observation. The second chooses a mathematical result and proves
both its representation at the final heap and the requested property.

For example, a caller may only promise to copy nonempty arrays. The
contract below allows the copy to live in newly allocated storage.
-/

namespace ComplexityDocs.Verification.IndexedTotal

open Complexity Complexity.Program

example (p : Program (Array Nat) (Array Nat))
    (copy : ∀ a, Language.FunctionTotal p.source p.fn
      (fun args heap => p.inputRepresentation.Rel a args heap ∧ a ≠ #[])
      (fun _ _ value finish => p.resultRepresentation.Rel a value finish)) :
    p.Correct (fun a => a ≠ #[]) (fun a b => b = a) := by
  refine Correct.of_functionTotalAt copy ?_ ?_
  · exact fun _ legal rep => ⟨rep, legal⟩
  · exact fun a _ _ _ observed => ⟨a, observed, rfl⟩

/-!
A contract for a scalar result can also give a stronger fact than needed.
The caller only uses the inequality implied by the exact count.
-/

example (p : Program (Array Nat) Nat)
    (count : ∀ a : Array Nat, Language.FunctionTotal p.source p.fn
      (p.inputRepresentation.Rel a)
      (fun _ _ value finish => p.resultRepresentation.Rel a.size value finish)) :
    p.Correct (fun _ => True) (fun a n => n ≤ a.size) := by
  refine Correct.of_functionTotalAt count ?_ ?_
  · exact fun _ _ rep => rep
  · exact fun a _ _ _ observed => ⟨a.size, observed, le_rfl⟩

/-!
The return observation matters. If the actual result represents a different
array, even a valid input and successful termination cannot establish a copy.
-/

example (p : Program (Array Nat) (Array Nat)) (a b : Array Nat)
    (legal : a ≠ #[]) (returned : p.Returns a b) (different : b ≠ a) :
    ¬ p.Correct (fun x => x ≠ #[]) (fun x y => y = x) := by
  intro correct
  obtain ⟨y, actual, same⟩ := correct a legal
  exact different ((returned.unique actual).trans same)

end ComplexityDocs.Verification.IndexedTotal

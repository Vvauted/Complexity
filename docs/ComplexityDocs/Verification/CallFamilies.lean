/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Examples.Language.OfferCells
import Complexity.Language.Verification.Path
import Complexity.Computability.Ram.Compiler.Language.LocalCalls

/-!
# Choosing a helper contract at each call

`Offer.Ops.relay` offers `v` to a cell and passes the old value to a
second offer. Here both arguments name the very same cell. If it held
`a`, the second offer is `a`, but the second read returns `min a v`.

List `lower_at` once. Its parameter describes the read at the current
heap. The first postcondition supplies the next read. The helper's
uniform work and depth bound gives no information about that value.

The last proof uses the same contracts on two arbitrary views, as in
`Offer.relay_cells`.
-/

namespace ComplexityDocs.Verification.CallFamilies

open Complexity.Language Complexity.Language.Examples.Offer Ram.LanguageCompiler

variable {xs : Buffer .nat} {i a v : Nat} {h : Heap}

/-- Each invocation pays the compiler's call cost with the certified helper price. -/
abbrev charge := callCost Ops.program Ops.lowerId lowerBudget.price.val

-- Two calls, the scalar return and function initialization.
example : relayBudget.price.val = charge + (charge + 4) + 2 := rfl
example : relayBudget.nesting.val = 1 := rfl

/-- Both paths start from one read. The calls reuse the same internal frame. -/
theorem sameCell (read : h.read xs i = .ok a) :
    TotalWP Ops.program Ops.relayBody (fun _ => False)
      (fun out s => out = min a v ∧ s.heap.read xs i = .ok (min a v))
      ⟨Ops.relay_args xs xs i i v, h⟩ ∧
    StmtWorkDepth Ops.program Ops.relayBody ⟨Ops.relay_args xs xs i i v, h⟩
      (charge + (charge + 4)) 1 := by
  constructor
  · source_path +local calls [lower_at]
    refine ⟨rfl, ?_⟩
    simp only [Nat.min_eq_left (min_le_left a v)] at *
    assumption
  · ram_source_calls +local using [lowerBudget.property, lower_at]
    all_goals exact Nat.le_refl _

/-!
## A parameter available only after the first call

To make the dependence on the entry heap visible, pin the start of
the helper's frame to `before`. This is a consequence of `lower_at`.
The continuation gets its own `before` from the first call's returned
heap, which cannot be named in the initial list of contracts.
-/

private theorem lowerFrom (before : Heap) (x : Nat) :
    Ops.lower_contract (fun xs i _ h => h = before ∧ h.read xs i = .ok x)
      (fun xs i v _ old finish => old = x ∧ finish.read xs i = .ok (min x v) ∧
        Heap.PreservesOutside {(xs.object, xs.offset + i)} before finish) := by
  apply FunctionTotal.consequence (lower_at x)
  · exact fun _ _ input => input.2
  · rintro args heap old finish ⟨rfl, _⟩ post
    exact post

/-- Under a strict decrease, using the original read again would give
the wrong return. Pinning both calls to the initial heap also fails. -/
theorem decrease (left : h.read xs i = .ok a) (v : Nat) (smaller : v < a) :
    TotalWP Ops.program Ops.relayBody (fun _ => False)
      (fun out s => out = v ∧ s.heap.read xs i = .ok v)
      ⟨Ops.relay_args xs xs i i v, h⟩ ∧
    StmtWorkDepth Ops.program Ops.relayBody ⟨Ops.relay_args xs xs i i v, h⟩
      (charge + (charge + 4)) 1 := by
  constructor
  · fail_if_success source_path +local calls [lower_at a]
    fail_if_success source_path +local calls [lowerFrom h a, lowerFrom h (min a v)]
    source_path +local calls [lowerFrom]
    refine ⟨Nat.min_eq_right smaller.le, ?_⟩
    simp only [Nat.min_eq_left (min_le_left a v)] at *
    rw [← Nat.min_eq_right smaller.le]
    assumption
  · fail_if_success ram_source_calls +local using [lower_at a, lowerBudget.property]
    fail_if_success
      ram_source_calls +local using [lowerBudget.property, lowerFrom h a, lowerFrom h (min a v)]
    ram_source_calls +local using [lowerBudget.property, lowerFrom]
    all_goals exact Nat.le_refl _

/-!
## Two views that may overlap

Only the two initial reads are given. The second call still receives
`a` as its offer. Its current cell holds `min a v` if the object and
absolute offset coincide, and `b` otherwise. Both paths discover this
conditional value at the heap returned by the first call.

For the final left read, `heap_frame` considers the second update in
the opposite direction. If the cells coincide, offering `a` again
cannot lower `min a v`.
-/

/-- Preserve both reads and the union frame with the original relay price. -/
theorem twoViews {ys : Buffer .nat} {j b : Nat}
    (left : h.read xs i = .ok a) (right : h.read ys j = .ok b) (v : Nat) :
    TotalWP Ops.program Ops.relayBody (fun _ => False)
      (fun out s => cellResult a b xs ys i j v h out s.heap)
      ⟨Ops.relay_args xs ys i j v, h⟩ ∧
    StmtWorkDepth Ops.program Ops.relayBody ⟨Ops.relay_args xs ys i j v, h⟩
      (charge + (charge + 4)) 1 := by
  constructor
  · source_path +local calls [lower_at]
    rename_i _ _ frame _ final stored last _
    refine ⟨rfl, ?_, stored, frame.trans_union last⟩
    let x := (xs.object, xs.offset + i)
    let y := (ys.object, ys.offset + j)
    let seen := if x = y then min a v else b
    have kept : final.read xs i = .ok (if y = x then min seen a else min a v) := by
      heap_frame
    rw [kept]
    congr 1
    apply ite_eq_right_iff.mpr
    intro same
    rw [show seen = min a v from if_pos same.symm, Nat.min_eq_left (min_le_left _ _)]
  · ram_source_calls +local using [lower_at, lowerBudget.property]
    all_goals exact Nat.le_refl _

end ComplexityDocs.Verification.CallFamilies

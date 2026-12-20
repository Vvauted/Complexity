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

Two different views may also name the same cell. For that more general
case, see `Offer.relay_cells` and `Heap.PreservesOutside.read_after_cell`.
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

end ComplexityDocs.Verification.CallFamilies

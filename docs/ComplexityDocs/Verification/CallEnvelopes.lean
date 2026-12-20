/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Examples.Language.DependentCalls
import Complexity.Computability.Ram.Compiler.Language.LocalCalls

/-!
# Bounding a scan whose prefix comes from another call

`Wrapper.scan` counts trailing matches in a prefix of the first array.
That count selects a prefix of the second array. The next scan starts
at its end and stops at a mismatch or the beginning. The views may overlap.

For the resource proof, let the first call reveal only that the prefix
fits and the heap is unchanged. Use `upper` to bound the second scan's
work and depth before the local return goes out of scope.
-/

namespace WorkDepth.CallEnvelopes

open Complexity.Language Ram.LanguageCompiler

variable (a b : Array Nat) (key len : Nat)

/-- A matching suffix fits in its prefix, which fits in the second array. -/
theorem runBound (i : Nat) (fits : i ≤ b.size) : run b key i ≤ b.size := by
  suffices run b key i ≤ i from this.trans fits
  clear fits
  induction i with
  | zero => exact Nat.le_refl _
  | succ i ih =>
    rw [run]
    split
    · exact Nat.succ_le_succ ih
    · exact Nat.zero_le _

-- Package the existing evaluation of one recursive count for either view.
private theorem count :
    Trailing.count_contract
      (fun xs k n h => k = key ∧ n = len ∧ xs.Contents h a ∧ n ≤ a.size)
      (fun _ _ _ h hits finish => hits = run a key len ∧ finish = h) := by
  apply (Trailing.count_total_iff _ _).mpr
  rintro xs _ _ h ⟨rfl, rfl, seen, fits⟩
  exact ⟨_, _, count_eval _ _ _ xs h seen fits, rfl, rfl⟩

-- The last conjunct of `ready` supplies the extra premise at the first call.
private theorem prefixFits :
    FunctionTotal Trailing.program Trailing.countId
      (fun args h => input a key len args h ∧ run a key len ≤ b.size)
      (fun _ h hits finish => (show Nat from hits) ≤ b.size ∧ finish = h) :=
  FunctionTotal.consequence (count a key len) (fun _ _ pre => pre.1)
    (fun _ _ _ _ pre post => ⟨Nat.le_trans (Nat.le_of_eq post.1) pre.2, post.2⟩)

/-- Unfold the per-match charge. The first run is already known to the caller.
Only the second run depends on the local return. -/
noncomputable def budget :
    FunctionBudgetOn Wrapper.program Wrapper.scanId (Wrapper.scan_onArgs (ready a b key len)) :=
  function_budget% Wrapper.program Wrapper.scanId on (Wrapper.scan_onArgs (ready a b key len))
    +local using [bounds a key len, prefixFits a b key len, bounds b key, count b key]
    via Wrapper.imports.Trailing.embedding simp [core] upper [runBound b key]

/-- Keep the exact result and heap from `scanTotal`. Both calls pay their
imported charges. The return costs four, entry costs two, and the calls
reuse the same stack space. -/
theorem scan :
    Wrapper.scan_contract (ready a b key len)
      (fun _ _ _ _ h result finish => result = run b key (run a key len) ∧ finish = h) ∧
    FunctionWorkDepth Wrapper.program Wrapper.scanId (Wrapper.scan_onArgs (ready a b key len))
      (fun _ _ => countWork (run a key len) + countWork b.size + 4 + 2)
      (fun _ _ => max (run a key len + 1) (b.size + 1)) := by
  refine ⟨scanTotal a b key len, ?_⟩
  rw [Nat.add_assoc (countWork _) (countWork _) 4]
  exact (budget a b key len).property

-- The same calculation interactively. A full-length prefix is legal.
example :
    FunctionWorkDepth Wrapper.program Wrapper.scanId (Wrapper.scan_onArgs (ready a b key len))
      (fun _ _ => countWork (run a key len) + countWork b.size + 4 + 2)
      (fun _ _ => max (run a key len + 1) (b.size + 1)) := by
  have strict (i : Nat) (fits : i < b.size) : run b key i ≤ b.size :=
    runBound b key i (Nat.le_of_lt fits)
  have workOnly (i : Nat) (fits : i ≤ b.size) : core (run b key i) ≤ core b.size :=
    Nat.add_le_add_right (Nat.mul_le_mul_right _ (runBound b key i fits)) _
  ram_source_calls_intro
  -- Unfolding `core` leaves the second run in both prices.
  fail_if_success
    ram_source_calls +local using [bounds a key len, prefixFits a b key len, bounds b key, count b key]
      via Wrapper.imports.Trailing.embedding simp [core]
  -- The first postcondition allows equality, so the strict premise fails.
  fail_if_success
    ram_source_calls +local using [bounds a key len, prefixFits a b key len, bounds b key, count b key]
      via Wrapper.imports.Trailing.embedding simp [core] upper [strict]
  -- Bounding only the work leaves the depth dependent on the return.
  fail_if_success
    ram_source_calls +local using [bounds a key len, prefixFits a b key len, bounds b key, count b key]
      via Wrapper.imports.Trailing.embedding upper [workOnly]
  ram_source_calls +local using [bounds a key len, prefixFits a b key len, bounds b key, count b key]
    via Wrapper.imports.Trailing.embedding simp [core] upper [runBound b key]
  case budget =>
    rw [Nat.add_assoc (countWork _) (countWork _) 4]
    exact Nat.le_refl _
  case capacity => exact Nat.le_refl _

end WorkDepth.CallEnvelopes

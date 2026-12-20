/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Examples.Language.WorkDepth
import Complexity.Computability.Ram.Compiler.Language.CallBudget

/-!
# A trailing run chooses the next prefix

The second scan uses exactly the number of matches returned by the first.
Both scans preserve the heap, so the views may overlap.
-/

namespace WorkDepth

open Complexity.Language Ram.LanguageCompiler

source_program Wrapper importing Trailing where
  def scan (xs : Buffer Nat) (ys : Buffer Nat) (key : Nat) (len : Nat) : Nat := do
    let hits ← Trailing.count xs key len
    let result ← Trailing.count ys key hits
    return result

variable (a b : Array Nat) (key len : Nat)

private theorem countTotal :
    Trailing.count_contract
      (fun xs k n h => k = key ∧ n = len ∧ xs.Contents h a ∧ n ≤ a.size)
      (fun _ _ _ h hits finish => hits = run a key len ∧ finish = h) := by
  apply (Trailing.count_total_iff _ _).mpr
  rintro xs _ _ h ⟨rfl, rfl, seen, fits⟩
  exact ⟨_, _, count_eval _ _ _ xs h seen fits, rfl, rfl⟩

/-- Only the selected prefix needs to fit the second view. -/
def ready (xs ys : Buffer .nat) (k n : Nat) (h : Heap) : Prop :=
  k = key ∧ n = len ∧ xs.Contents h a ∧ ys.Contents h b ∧
    n ≤ a.size ∧ run a key len ≤ b.size

/-- Both scans terminate and preserve all initial observations. -/
theorem scanTotal :
    Wrapper.scan_contract (ready a b key len)
      (fun _ _ _ _ h result finish =>
        result = run b key (run a key len) ∧ finish = h) := by
  apply (Wrapper.scan_total_iff _ _).mpr
  rintro xs ys k n h ⟨rfl, rfl, left, right, fit, next⟩
  refine ⟨run b k (run a k n), h, ?_, rfl, rfl⟩
  rw [Wrapper.scan_eq]
  simp [source_eval, count_eval a k n xs h left fit, count_eval b k _ ys h right next]

/-- Infer work and nesting for both recursive scans on the stated input domain. -/
noncomputable def scanBudget :
    FunctionBudgetOn Wrapper.program Wrapper.scanId (Wrapper.scan_onArgs (ready a b key len)) :=
  function_budget% Wrapper.program Wrapper.scanId on (Wrapper.scan_onArgs (ready a b key len))
    using [(bounds a key len, countTotal a key len),
           (bounds b key (run a key len), countTotal b key (run a key len))]
    via Wrapper.imports.Trailing.embedding

-- Heap preservation alone cannot identify the second prefix.
#guard_msgs (drop info) in
#check_failure
  let heapOnly : FunctionTotal Trailing.program Trailing.countId (input a key len)
      (fun _ initial _ finish => finish = initial) :=
    FunctionTotal.consequence (countTotal a key len) (fun _ _ h => h)
      (fun _ _ _ _ _ post => post.2)
  function_budget% Wrapper.program Wrapper.scanId on (Wrapper.scan_onArgs (ready a b key len))
    using [(bounds a key len, heapOnly),
           (bounds b key (run a key len), countTotal b key (run a key len))]
    via Wrapper.imports.Trailing.embedding

/-- The imported recursive function pays its wrapper and the caller's call overhead. -/
abbrev countWork (hits : Nat) : Nat :=
  callCost Wrapper.program (Wrapper.imports.Trailing.map.toFun Trailing.countId)
    (core hits + 2)

/-- Add both calls and the scalar return. The calls share stack capacity. -/
theorem scanBounds :
    FunctionWorkDepth Wrapper.program Wrapper.scanId (Wrapper.scan_onArgs (ready a b key len))
      (fun _ _ => countWork (run a key len) + countWork (run b key (run a key len)) + 4 + 2)
      (fun _ _ => max (run a key len + 1) (run b key (run a key len) + 1)) := by
  rw [Nat.add_assoc (countWork _) (countWork _) 4]
  exact (scanBudget a b key len).property

end WorkDepth

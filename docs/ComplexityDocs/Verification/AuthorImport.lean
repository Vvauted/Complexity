/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Program.Automation

/-!
# Reading two cells with the author import

The helper reads one cell. The caller can use the same index twice.
The helper contract preserves the heap, so the second call can reuse
the initial snapshot. Give `source_path calls` one contract per call.
For `function_budget% … +local`, list the available proofs once. The
budget checker verifies the input at each call before reusing them.
-/

namespace ComplexityDocs.Verification.AuthorImport

open Complexity.Language Ram.LanguageCompiler

source_program Samples where
  def fetch (xs : Buffer Nat) (i : Nat) : Nat := do
    let value ← xs.get i
    return value
  def addPair (xs : Buffer Nat) (i : Nat) (j : Nat) : Nat := do
    let x ← fetch xs i
    let y ← fetch xs j
    return x + y

variable (a : Array Nat)

/-- Replay the source equation at a concrete entry when only the read is needed. -/
theorem fetchResult {xs : Buffer .nat} {i : Nat} {h : Heap}
    (seen : xs.Contents h a) (bound : i < a.size) :
    Samples.fetch xs i h = Part.some (.ok a[i], h) := by
  source_replay Samples.fetch_eq using [seen.read bound]

private theorem fetchTotal : Samples.fetch_contract
    (fun xs i h => xs.Contents h a ∧ i < a.size)
    (fun xs i h value finish => h.read xs i = .ok value ∧ finish = h) := by
  apply FunctionTotal.of_wp
  rintro args h ⟨seen, bound⟩
  source_path +access
  exact ⟨seen.read bound, rfl⟩

/-- Both indices refer to the same array. -/
def ready (xs : Buffer .nat) (i j : Nat) (h : Heap) :=
  xs.Contents h a ∧ i < a.size ∧ j < a.size

/-- The two observations describe the same entry heap. -/
theorem addPairTotal : Samples.addPair_contract (ready a)
    (fun xs i j h result finish => finish = h ∧
      ∃ x y, h.read xs i = .ok x ∧ h.read xs j = .ok y ∧ result = x + y) := by
  apply FunctionTotal.of_wp
  intro args h input
  source_path calls [fetchTotal a, fetchTotal a]
  exact ⟨rfl, _, _, by assumption, by assumption, rfl⟩

private def fetchBudget := function_budget% Samples.program Samples.fetchId

/-- A local collection supplies the helper proofs once for both calls. -/
def pairBudget := function_budget% Samples.program Samples.addPairId on
  (Samples.addPair_onArgs (ready a)) +local using [fetchTotal a, fetchBudget.property]

-- Sequential calls reuse the same level. This budget is conditional
-- on successful realization. Word bounds for the sum remain separate.
example : (pairBudget a).depth = 1 := rfl

-- A certificate for one index cannot justify the other call.
#check_failure function_budget% Samples.program Samples.addPairId on
  (Samples.addPair_onArgs (fun xs i _ h => xs.Contents h a ∧ i < a.size))
  +local using [fetchTotal a, fetchBudget.property]

end ComplexityDocs.Verification.AuthorImport

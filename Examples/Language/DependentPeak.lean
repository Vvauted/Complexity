/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Examples.Language.PeakBudget
import Complexity.Language.Verification.Path

/-!
# Maximum over the largest requested prefix

One bisection finds the largest length among the first `count` requests.
Another finds the maximum over exactly that prefix of the data. The
views may overlap. The first result determines the second work and
depth, but the size of the data bounds both before the first call.
-/

namespace Complexity.Language.Examples.Peak
open Ram.LanguageCompiler Complexity.BinarySplit

source_program Requests importing Divide where
  def largest (requests : Buffer Nat) (data : Buffer Nat) (count : Nat) : Nat := do
    let len ← Divide.peak requests 0 count
    let result ← Divide.peak data 0 len
    return result

namespace Requests

variable (a b : Array Nat)

/-- A legal prefix of the observed buffer. -/
private def prefixInput (xs : Buffer .nat) (lo n : Nat) (h : Heap) :=
  xs.Contents h a ∧ lo = 0 ∧ n ≤ a.size

private theorem prefixTotal :
    Divide.peak_contract (prefixInput a)
      (fun _ _ n h value after => after = h ∧ IsPeak a 0 n value) := by
  apply FunctionTotal.consequence (peak_total a)
  · rintro args h ⟨obs, lo, fit⟩
    exact ⟨obs, by simpa [lo] using fit⟩
  · rintro args h v after ⟨_, lo, _⟩ ⟨eq, peak⟩
    exact ⟨eq, by simpa [lo] using peak⟩

/-- Specialize the measured bisection at the actual length in the call. -/
private theorem prefixBounds :
    FunctionWorkDepth Divide.program Divide.peakId
      (Divide.peak_onArgs (prefixInput a))
      (fun args _ => work toll args.tail.tail.head + 2)
      (fun args _ => depth args.tail.tail.head) := by
  ram_source_bounds_intro (xs lo n)
  rintro h ⟨obs, rfl, fit⟩
  have bound : 0 + n ≤ a.size := by simpa using fit
  ram_from_measurement using (measured (a := a))

/-- Both input views are observed on the same heap. -/
def ready (requests data : Buffer .nat) (n : Nat) (h : Heap) :=
  n ≤ a.size ∧ requests.Contents h a ∧ data.Contents h b

variable (safe : ∀ i (hi : i < a.size), a[i] ≤ b.size)

include safe in
/-- The selected length is zero or occurs in the request table. -/
private theorem requestTotal :
    Divide.peak_contract (prefixInput a)
      (fun _ _ n h v after => after = h ∧ IsPeak a 0 n v ∧ v ≤ b.size) := by
  apply FunctionTotal.consequence (prefixTotal a) (fun _ _ h => h)
  rintro args h v after _ ⟨eq, peak⟩
  change IsPeak a 0 args.tail.tail.head v at peak
  refine ⟨eq, peak, ?_⟩
  by_cases hn : args.tail.tail.head = 0
  · rw [peak.empty hn]
    simp
  obtain ⟨i, _, hi, hv⟩ := peak.attained (Nat.pos_of_ne_zero hn)
  rw [hv]
  exact safe i (hi.trans_le peak.inBounds)

private theorem workMax (n : Nat) (h : n ≤ b.size) : work toll n ≤ work toll b.size := by
  unfold work
  exact Nat.mul_le_mul_right _ (by omega)

private theorem depthMax (n : Nat) (h : n ≤ b.size) : depth n ≤ depth b.size :=
  Nat.clog_mono_right 2 h

include safe in
/-- Both maxima refer to the real intervals, and the heap is preserved. -/
theorem largestTotal :
    largest_contract (ready a b)
      (fun _ _ n h result finish => finish = h ∧
        ∃ m, IsPeak a 0 n m ∧ m ≤ b.size ∧ IsPeak b 0 m result) := by
  apply FunctionTotal.of_wp
  intro args heap input
  source_path +local calls [requestTotal a b safe, prefixTotal b] via imports.Divide.embedding
  refine ⟨rfl, ?_⟩
  rename_i len first fits _ result second _
  exact ⟨len, first, fits, second⟩

/-- A single pair of prices covering every legal request count. -/
noncomputable def budget :=
  function_budget% program largestId on (largest_onArgs (ready a b))
    +local using [requestTotal a b safe, prefixTotal b, prefixBounds a, prefixBounds b]
    via imports.Divide.embedding upper [workMax b, depthMax b, workMax a, depthMax a]

/-- The imported call includes initialization of the callee. -/
abbrev charge (n : Nat) :=
  callCost program (imports.Divide.map.toFun Divide.peakId) (work toll n + 2)

include safe in
/-- Charge both calls and the return, sharing stack capacity. -/
theorem largestBounds :
    FunctionWorkDepth program largestId (largest_onArgs (ready a b))
      (fun _ _ => charge a.size + (charge b.size + 4) + 2)
      (fun _ _ => max (depth a.size + 1) (depth b.size + 1)) :=
  (budget a b safe).property

include safe in
/-- With the input in scope, retain the exact first interval length. -/
theorem largestAtCount :
    FunctionWorkDepth program largestId (largest_onArgs (ready a b))
      (fun args _ => charge args.tail.tail.head + (charge b.size + 4) + 2)
      (fun args _ => max (depth args.tail.tail.head + 1) (depth b.size + 1)) := by
  ram_source_bounds_intro (requests data count)
  rintro heap ⟨fit, left, right⟩
  -- A maximum with no length guarantee cannot justify the second call.
  fail_if_success
    ram_source_calls +local using [prefixTotal a, prefixTotal b, prefixBounds a, prefixBounds b]
      via imports.Divide.embedding upper [workMax b, depthMax b]
  -- A work inequality alone leaves the second depth dependent on the return.
  fail_if_success
    ram_source_calls +local using [requestTotal a b safe, prefixTotal b, prefixBounds a, prefixBounds b]
      via imports.Divide.embedding upper [workMax b]
  ram_source_calls +local using [requestTotal a b safe, prefixTotal b, prefixBounds a, prefixBounds b]
    via imports.Divide.embedding upper [workMax b, depthMax b]
  all_goals exact Nat.le_refl _

-- One unit of initialization cannot cover the generated allowance.
include safe in
example : ¬ ((budget a b safe).work ≤ charge a.size + (charge b.size + 4) + 1) := by
  rw [show (budget a b safe).work = charge a.size + (charge b.size + 4) + 2 from rfl]
  exact Nat.not_le_of_lt (Nat.lt_succ_self (charge a.size + (charge b.size + 4) + 1))

end Requests

end Complexity.Language.Examples.Peak

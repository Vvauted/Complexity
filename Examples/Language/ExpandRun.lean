/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Program.ParsedResources

/-!
# Expanding a run

The two words `#[3, 7]` describe the array `#[7, 7, 7]`. The input always has
two words, but writing the output takes time linear in the count. In particular
the decoder must handle count zero without assuming that an output cell exists.

The specification interprets the packet as a pair. The implementation receives
only the words and executes both reads. The output decoder simply observes the
returned array. No part of the specification constructs an answer for the code.
-/

namespace Complexity.Examples.ExpandRun

open Language Program Ram.LanguageCompiler

/-- Accept exactly one count and one value. -/
def decode (xs : Array Nat) : Option (Nat × Nat) :=
  match xs.toList with
  | [n, x] => some (n, x)
  | _ => none

theorem roundtrip (n x : Nat) : decode #[n, x] = some (n, x) := rfl

private theorem packet {xs : Array Nat} {q : Nat × Nat} (h : decode xs = some q) :
    xs = #[q.1, q.2] := by
  unfold decode at h
  split at h
  · rename_i n x words
    obtain rfl := Option.some.inj h
    exact Array.ext' words
  · contradiction

source_program Expand where
  def run (xs : Array Nat) : Array Nat := do
    let count := xs.getD 0 0
    let value := xs.getD 1 0
    return Array.replicate count value

def expand : Complexity.Program (Array Nat) (Array Nat) := program% Expand.run

private theorem raw_correct :
    expand.Correct (fun _ => True) (fun xs ys =>
      ys = Array.replicate (xs.getD 0 0) (xs.getD 1 0)) := by
  program_correct Expand.run using fun _ => by simp [Expand.run_model]

/-- Every parsed input produces exactly the requested array, independently
of a time or space budget. -/
theorem correct :
    expand.CorrectParsed decode some (fun _ => True)
      (fun q ys => ys = Array.replicate q.1 q.2) := by
  intro xs q parsed _
  obtain ⟨ys, returned, result⟩ := raw_correct xs trivial
  refine ⟨ys, ys, returned, rfl, ?_⟩
  rw [packet parsed] at result
  exact result

/-- Every operation fits. The requested length is a word in the registered
input, so the input width already reserves enough space for the fresh array. -/
private theorem measured (xs : Array Nat) (w : Nat) (h : Program.width 0 xs ≤ w) :
    ArenaMeasured expand.source w (Ram.LanguageCompiler.ArrayFunction.heapLimit w) 1
      (expand.source.body expand.fn)
      (fun _ control _ steps => ∃ value, control = .returned value ∧
        steps ≤ 14 * xs.getD 0 0 + 1000)
      ⟨expand.args xs, Input.heap xs⟩ (RamInput.cursor xs) := by
  have zero := Nat.two_pow_pos w
  have one := Nat.one_lt_two_pow (Nat.ne_of_gt
    (Ram.LanguageCompiler.ArrayFunction.width_pos (Program.width_base h)))
  have sourceFits : EnvFits w (Input.args xs) :=
    RamInput.fits xs w (Program.width_base h)
  have countFits := RamInput.array_getD_zero_fits xs h 0
  have valueFits := RamInput.array_getD_zero_fits xs h 1
  have first := RamInput.array_getD_measured (depth := 0)
    (limit := Ram.LanguageCompiler.ArrayFunction.heapLimit w) xs h 0 0 zero zero
  have second := RamInput.array_getD_measured (depth := 0)
    (limit := Ram.LanguageCompiler.ArrayFunction.heapLimit w) xs h 1 0 one zero
  have allocated := Buffer.Replicate.replicateNat_arenaMeasured (depth := 0)
    (xs.getD 0 0) (xs.getD 1 0) (Input.heap xs)
    countFits valueFits
    (RamInput.array_reserve_getD xs h 0)
  have readCost := Buffer.GetD.getNat_arenaCostBound w
    (Ram.LanguageCompiler.ArrayFunction.heapLimit w) 0
  have firstBound := first.with_call_bound (args := id)
    (x := Language.Buffer.GetD.getNat_args (Input.args xs).head 0 0) readCost trivial
  have secondBound := second.with_call_bound (args := id)
    (x := Language.Buffer.GetD.getNat_args (Input.args xs).head 1 0) readCost trivial
  have fillBound := allocated.with_call_bound (x := (xs.getD 0 0, xs.getD 1 0))
    (Buffer.Replicate.replicateNat_arenaCostBound w _ 0) trivial
  have readSteps : Buffer.GetD.getNatBodyCost.val ≤ 100 := by decide
  have fillSteps : (Buffer.Replicate.replicateNatBodyCost (xs.getD 0 0)).val ≤
      14 * xs.getD 0 0 + 100 := by
    rw [Buffer.Replicate.replicateNatBodyCost_linear]
    exact Nat.add_le_add_left (by decide) _
  program_wrapper_measured [firstBound, secondBound, fillBound]
  all_goals dsimp only at *
  all_goals program_wrapper_steps
  all_goals omega

/-- The same execution is linear in the expanded length in both instructions
and physical words. The two constants account for different initial costs. -/
theorem resources :
    expand.TimeSpaceOParsed decode (fun _ => True) Prod.fst Prod.fst := by
  apply Program.TimeSpaceOParsed.of_measured 1 0 (fun xs => 14 * xs.getD 0 0 + 1000)
    14 1000 14 1003
  · intro xs q _ _ w h
    exact measured xs w ((Program.width_le_timeWidth _ _ _).trans h)
  · intro xs q parsed _
    rw [packet parsed]
    exact Nat.le_refl _
  · intro xs q parsed _
    rw [packet parsed]
    change 3 + (14 * q.1 + 1000) ≤ 14 * q.1 + 1003
    omega

/-- With two byte-sized fields, the same implementation also fits literal
budgets at width 64. This proof reuses the body calculation directly. No
asymptotic coefficient can be chosen in the finite contract. -/
theorem byte_resources :
    expand.TimeSpaceBoundParsed decode (fun q => q.1 ≤ 255 ∧ q.2 ≤ 255)
      64 (fun _ => 5000) (fun _ => 5003) := by
  apply Program.TimeSpaceBoundParsed.of_runs
  rintro xs ⟨n, x⟩ parsed ⟨hn, hx⟩
  rw [packet parsed]
  have admitted : Program.width 0 #[n, x] ≤ 64 := by
    apply Program.width_le_of_word_bounds (lengthBound := 2) (valueBound := 255)
    · exact Nat.le_refl _
    · intro value member
      change value ∈ [n, x] at member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl <;> assumption
    · decide
  have capacity : FunctionCapacity expand.source expand.fn 64 1
      (Ram.LanguageCompiler.ArrayFunction.heapLimit 64) := by
    refine ⟨by decide, ?_, by decide⟩
    rw [lowerCode, Ram.LocalCompiler.rawLink_length]
    decide +kernel
  have run := Program.RunsWithin.of_measured (program := expand)
    (Program.width_base admitted) capacity (measured _ _ admitted)
  have total : expand.invocationBound (14 * n + 1000) ≤ 5000 := by
    rw [Program.invocationBound_eq]
    have overhead : expand.invocationBound 0 ≤ 400 := by decide
    omega
  exact ⟨admitted, run.mono total (Nat.add_le_add_left total 3)⟩

end Complexity.Examples.ExpandRun

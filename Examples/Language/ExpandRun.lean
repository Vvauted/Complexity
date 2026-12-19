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
open scoped Complexity.Program.ArrayCertificates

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
private theorem measured :
    expand.BodyBound 1 0 (fun xs => 14 * xs.getD 0 0 + 1000) := by
  intro xs _ w h
  program_array_input h [0, 1]
  program_wrapper_measured
  all_goals program_cost_arith

private theorem packetCursor (n x : Nat) : RamInput.cursor #[n, x] = 3 := rfl
private theorem packetCount (n x : Nat) : #[n, x].getD 0 0 = n := rfl

/-- The same execution is linear in the expanded length in both instructions
and physical words. The two constants account for different initial costs. -/
theorem resources :
    expand.TimeSpaceOParsed decode (fun _ => True) Prod.fst Prod.fst := by
  program_resources measured =>
    intro xs q parsed _
    rw [packet parsed]
    simp only [packetCursor, packetCount]

/-- With two byte-sized fields, the same implementation also fits literal
budgets at width 64. This proof reuses the body calculation directly. No
asymptotic coefficient can be chosen in the finite contract. -/
theorem byte_resources :
    expand.TimeSpaceBoundParsed decode (fun q => q.1 ≤ 255 ∧ q.2 ≤ 255)
      64 (fun _ => 5000) (fun _ => 5003) := by
  apply Program.TimeSpaceBoundParsed.of_body measured
  · refine ⟨by decide, ?_, by decide⟩
    rw [lowerCode, Ram.LocalCompiler.rawLink_length]
    decide +kernel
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
  have total : expand.invocationBound (14 * n + 1000) ≤ 5000 := by
    rw [Program.invocationBound_eq]
    have overhead : expand.invocationBound 0 ≤ 400 := by decide
    omega
  exact ⟨trivial, admitted, total, Nat.add_le_add_left total 3⟩

end Complexity.Examples.ExpandRun

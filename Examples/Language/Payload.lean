/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Program.ParsedResources
import Complexity.Computability.Ram.Compiler.Language.Arena.Measured.FragmentCost
import Complexity.Computability.Ram.Compiler.Language.Program.ScalarFootprint

/-!
# Payload length through two partial decoders

A length field counts bytes. The specification counts two-byte units and
reserves two units for a header. Subtraction on natural numbers saturates at
zero, so the equation relating the payload to the full length needs a legal
input. The same premise lets us load the literal four at every admitted width.
-/

namespace Complexity.Examples.Payload

open Program Ram.LanguageCompiler

/-- Reject odd byte counts at either end of the program. -/
def units (bytes : Nat) : Option Nat :=
  if bytes % 2 = 0 then some (bytes / 2) else none

/-- All unit counts admit a byte encoding. -/
theorem encode (n : Nat) : units (2 * n) = some n := by
  simp [units]

private theorem packet {bytes n : Nat} (parsed : units bytes = some n) :
    bytes = 2 * n := by
  unfold units at parsed
  split at parsed
  · have := Option.some.inj parsed
    omega
  · contradiction

source_program Header where
  def size (bytes : Nat) : Nat := do
    return bytes - 4

/-- The raw program sees only the byte count. -/
def size : Complexity.Program Nat Nat := program% Header.size

private theorem raw :
    size.Correct (fun bytes => 4 ≤ bytes) (fun bytes left => left + 4 = bytes) := by
  program_correct Header.size using fun bytes legal => by
    simp [Header.size_model]
    omega

private theorem allowed (bytes n : Nat) (parsed : units bytes = some n) (legal : 2 ≤ n) :
    4 ≤ bytes := by rw [packet parsed]; omega

private def bodyCost := fragment_cost% Header.program Header.sizeBody

private theorem shape :
    size.FootprintBound 0 0 (fun _ => bodyCost.val) (fun _ => 1) (fun bytes => 4 ≤ bytes) := by
  apply FootprintBound.of_nat_on
  intro bytes legal w _ fits
  ram_source_arena_step
  · exact ⟨fits, legal.trans_lt fits⟩
  · exact (Nat.sub_le bytes 4).trans_lt fits
  · decide

private theorem decode_result (bytes n : Nat) (parsed : units bytes = some n)
    (legal : 2 ≤ n) (left : Nat) (result : left + 4 = bytes) :
    ∃ answer, units left = some answer ∧ answer + 2 = n := by
  rw [packet parsed] at result
  have h : left = 2 * (n - 2) := by omega
  rw [h]
  exact ⟨n - 2, encode _, Nat.sub_add_cancel legal⟩

/-- The actual output decodes to a payload exactly two units shorter. -/
theorem correct : size.CorrectParsed units units (fun n => 2 ≤ n)
    (fun n answer => answer + 2 = n) :=
  CorrectParsed.of_correct raw allowed decode_result

/-- The measured body and the frame both have input-independent bounds. -/
theorem resources : size.TimeSpaceOParsed units (fun n => 2 ≤ n)
    (fun _ => 1) (fun _ => 1) := by
  program_footprint shape using allowed

-- A malformed field and a complete header with no payload.
example : units 5 = none := by decide
example : ∃ output, size.Returns 4 output ∧ units output = some 0 := by
  obtain ⟨output, answer, returned, decoded, h⟩ := correct 4 2 rfl le_rfl
  have : answer = 0 := by omega
  exact ⟨output, returned, this ▸ decoded⟩

-- An incomplete header decodes, but no answer satisfies the promised equation.
example : ¬ size.CorrectParsed units units (fun _ => True)
    (fun n answer => answer + 2 = n) := by
  intro total
  obtain ⟨_, answer, _, _, h⟩ := total 2 1 rfl trivial
  omega

end Complexity.Examples.Payload

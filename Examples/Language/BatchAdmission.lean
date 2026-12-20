import Examples.Language.ArenaSeries
import Complexity.Computability.Ram.Compiler.Language.Arena.Series.Admission

/-!
# Admitting a batch of compiled list insertions

Each insertion retains three words. Check payloads individually and reserve
space once for the whole batch, starting at the current arena cursor.
-/

namespace Complexity.Language.Examples.LinkedList.Batch

open Ram.LanguageCompiler NativeConstruction.Source

variable {w limit : Nat} {m : Model} {heads : List Nat}

/-- Sufficient headroom for all intermediate cursors, including a nonzero start. -/
theorem legal_of_room (payload : ∀ x ∈ heads, x < 2 ^ w)
    (room : m.cursor + heads.length * 3 ≤ limit) :
    plan.Legal (allowed w limit) m heads := by
  refine ArenaSeries.Legal.of_reservation (used := Model.cursor) (limit := limit)
    (cost := fun _ => Reservation.keep 3) (inv := fun _ => True) payload trivial ?_
    (fun _ _ _ fits space => ⟨⟨fits, space⟩, trivial, Nat.le_refl _⟩)
  exact (Nat.add_le_add_left
    (Reservation.summarize_peak_le_length_mul _ (fun _ _ => Nat.le_refl 3)) _).trans room

/-- Reuse the compiled calls and their source, representation and resource guarantees. -/
theorem execute_of_room
    (capacity : FunctionCapacity NativeConstruction.Source.program prependId w 1 limit)
    {s : Session.State w limit} (initial : Matches m s)
    (payload : ∀ x ∈ heads, x < 2 ^ w) (room : m.cursor + heads.length * 3 ≤ limit) :
    ∃ final steps accesses frames, plan.Run m s heads final steps accesses frames ∧
      plan.Eval m s.heap heads final.heap ∧ Matches (plan.finish m heads) final ∧
      steps ≤ heads.length * prependSteps ∧ frames ≤ 2 ∧
      accesses.card ≤ limit + 2 * Ram.ABI.frameSize
        (programControl NativeConstruction.Source.program) :=
  execute capacity initial (legal_of_room payload room)

-- Both payloads fit and either fits alone. The second allocation lacks one word.
example (m : Model) :
    plan.Legal (allowed 1 (m.cursor + 5)) m [0] ∧
    plan.Legal (allowed 1 (m.cursor + 5)) m [1] ∧
    ¬ plan.Legal (allowed 1 (m.cursor + 5)) m [0, 1] := by
  simp [ArenaSeries.Legal, allowed, plan]

-- Exactly enough space for two nodes cannot admit an out-of-range second payload.
example (m : Model) :
    plan.Legal (allowed 1 (m.cursor + 6)) m [0, 1] ∧
    ¬ plan.Legal (allowed 1 (m.cursor + 6)) m [0, 2] := by
  simp [ArenaSeries.Legal, allowed, plan]

end Complexity.Language.Examples.LinkedList.Batch

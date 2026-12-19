/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Examples.Language.SuffixAutomaton.Sequence
import Complexity.Computability.Ram.Compiler.Language.ArrayFunction.Input

/-! # Launch from a single preloaded zero table

The generic table-width inequality already implies the library's input
width requirement. The fixed high stack does not enlarge the seeded prefix.
-/

namespace Complexity.Language.Examples.SuffixAutomaton.Bridge

open Ram.LanguageCompiler Ram.LanguageCompiler.ArrayFunction Complexity.Language.ArrayFunction

variable {n bits next i r : Nat} {cs : List Bool} {out : Table}

theorem zeroTable_width (fit : 32*n+36 < 2^bits) :
    1 + inputWordWidth (zeroTable n) ≤ bits := by
  have size := (initial n).1.size
  have small : inputMax (zeroTable n) ≤ (zeroTable n).size := by
    unfold inputMax
    cases found : (zeroTable n).toList.max? with
    | none => exact Nat.zero_le _
    | some v =>
      obtain ⟨j, hj, eq⟩ := List.mem_iff_getElem.mp (List.max?_mem found)
      rw [Array.getElem_toList] at eq
      exact eq ▸ ((initial n).1.small j (by simpa [zeroTable] using hj)).le
  change (zeroTable n).size = _ at size
  unfold inputWordWidth
  have low := Nat.log2_self_le (n := (zeroTable n).size + inputMax (zeroTable n) + 2)
    (by omega)
  by_contra bad
  have le := Nat.pow_le_pow_right (by decide : 0 < 2)
    (show bits ≤ Nat.log2 ((zeroTable n).size + inputMax (zeroTable n) + 2) + 1 by omega)
  rw [pow_succ] at le
  omega

/-- Restrict the input arena once. No later call needs a new placement proof. -/
theorem zeroTable_ready (fit : 32*n+36 < 2^bits) :
    ArenaRep (placement bits) (cursor (zeroTable n)) (cursor (zeroTable n))
      (inputHeap (zeroTable n)) (Ram.LanguageCompiler.ArrayFunction.entry bits (zeroTable n)) := by
  have arena := input_arenaRep (zeroTable_width fit)
  apply arena.restrict_limit le_rfl arena.cursor_le
  intro id obj _ _
  unfold placement cursor
  rw [Ram.Word.ofNat_toNat_of_lt (by omega : 1 < 2^bits)]
  omega

/-- The result keeps all actual machine endpoints, the two change counts,
the table observation at the final heap and the physical footprint. -/
def PreloadedRun (bits n : Nat) (cs : List Bool) (out : Table) (next i r : Nat) : Prop :=
  let a := zeroTable n
  ∃ q g z steps touched,
    Invocations (inputBuffer a) n (heapLimit bits) (cursor a) (cursor a)
      (placement bits) (inputHeap a) (Ram.LanguageCompiler.ArrayFunction.entry bits a)
        a 1 2 cs q g z out next i r steps touched ∧
    (inputBuffer a).Contents g out ∧ Storage out next n ∧
    ArenaRep q (cursor a) (cursor a) g z ∧
    2 + cs.length ≤ next ∧ next ≤ 2 + 2*cs.length ∧
    steps ≤ (price 0 0 + perChange * 3) * cs.length ∧
    touched.card ≤ 4*(2*n+2) + 1 + Ram.ABI.frameSize (programControl SAM.program)

theorem Series.preloaded (s : Series (zeroTable n) 1 2 [] cs out next i r)
    (fit : 32*n+36 < 2^bits)
    (cap : FunctionCapacity SAM.program SAM.extendId bits 0 (heapLimit bits)) :
    PreloadedRun bits n cs out next i r := by
  simpa only [PreloadedRun, cursor, zeroTable, Array.size_replicate] using
    s.runLinear (inputBuffer_contents _) fit cap
      (cursor_le_heapLimit (zeroTable_width fit)) (zeroTable_ready fit)

/-- A nonempty history cannot discard a dirty first spare row. -/
example {a : Table} {last f n limit H cur : Nat} {xs : Buffer .nat}
    {p : Nat → Ram.Word bits} {e s q g z steps touched} {c : Bool}
    (dirty : a.getD (4*f+1) 0 ≠ 0) :
    ¬ Invocations xs n limit H cur p e s a last f (c :: cs)
      q g z out next i r steps touched := by
  intro runs
  cases runs with
  | cons step _ _ _ _ _ _ _ _ => exact dirty (step.spare _ (by omega) (by omega))

end Complexity.Language.Examples.SuffixAutomaton.Bridge

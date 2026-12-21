/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Examples.Language.SuffixAutomaton.Sequence.Preloaded
import Examples.Language.SuffixAutomaton.Representation.Transition

/-! # Compiled binary suffix automaton construction from the empty word

Each request launches the existing extension trampoline on the previous
halted memory. The cost includes all invocations and halts. Initial table
loading and delivery of the request bits are outside that boundary.
-/

namespace Complexity.Language.Examples.SuffixAutomaton.Bridge

open Endpos Ram.LanguageCompiler Ram.LanguageCompiler.ArrayFunction
open Complexity.Language.ArrayFunction

/-- Enough bits for the table arithmetic, emitted code and one frame in
the upper half of memory. The width depends only on length and the program. -/
def wordBits (n : Nat) : Nat :=
  max (Nat.log2 (32*n+36) + 1)
    (Nat.log2 (max (lowerCode SAM.program SAM.extendId).length
      (Ram.ABI.frameSize (programControl SAM.program))) + 2)

theorem wordBits_fit {bits n : Nat} (wide : wordBits n ≤ bits) :
    32*n+36 < 2^bits ∧ FunctionCapacity SAM.program SAM.extendId bits 0 (heapLimit bits) := by
  have data : Nat.log2 (32*n+36) + 1 ≤ bits := (le_max_left _ _).trans wide
  exact ⟨(Nat.lt_log2_self (n := 32*n+36)).trans_le (Nat.pow_le_pow_right (by decide) data),
    capacity_of_log2 (by simpa only [Nat.zero_add, Nat.one_mul] using
      (le_max_right _ _).trans wide)⟩

/-- At every admitted width the represented output and the resource
bounds refer to one chain of actual runner equations. No Series, storage
invariant, counter estimates or launches are assumed. -/
theorem compiledFromZero (cs : List Bool) {bits : Nat} (wide : wordBits cs.length ≤ bits) :
    let a := zeroTable cs.length
    ∃ out next i r num q g z steps touched,
      Invocations (inputBuffer a) cs.length (heapLimit bits) (cursor a) (cursor a)
        (placement bits) (inputHeap a) (Ram.LanguageCompiler.ArrayFunction.entry bits a)
        a 1 2 cs q g z out next i r steps touched ∧
      (inputBuffer a).Contents g out ∧ Storage out next cs.length ∧
      ArenaRep q (cursor a) (cursor a) g z ∧
      Rows cs.reverse next num (view out) ∧ totals [] cs = (i, r) ∧
      i + r ≤ 3 * cs.length ∧
      2 + cs.length ≤ next ∧ next ≤ 2 + 2*cs.length ∧
      steps ≤ (price 0 0 + perChange * 3) * cs.length ∧
      touched.card ≤ 4*(2*cs.length+2) + 1 + Ram.ABI.frameSize (programControl SAM.program) := by
  obtain ⟨fit, cap⟩ := wordBits_fit wide
  obtain ⟨out, next, i, r, num, s, _, rows, counts, linear⟩ := reachable cs
  obtain ⟨q, g, z, steps, touched, runs, table, spare, memory, bounds⟩ :=
    Series.preloaded (n := cs.length) s fit cap
  exact ⟨out, next, i, r, num, q, g, z, steps, touched, runs, table, spare, memory,
    rows, counts, linear, bounds⟩

end Complexity.Language.Examples.SuffixAutomaton.Bridge

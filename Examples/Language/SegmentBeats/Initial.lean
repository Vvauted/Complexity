/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Examples.Language.SegmentBeats.Initial.Buffers
import Examples.Language.SegmentBeats.Sequence

/-! # Nonvacuity of the preloaded range-update interface

The initial arrays are built from arbitrary positive bounded keys on
[0, 2^h). The external host prepares those objects and supplies each
request. The charged executions begin with the first root invocation.
-/

namespace Complexity.Examples.SegmentBeats.Initial
open Complexity.Language Complexity.Language.Examples.SegmentBeats
open Complexity.Program Ram.LanguageCompiler

variable {w K h : Nat} {x : Nat → Nat} {us : List Cut}

/-- Concrete witnesses including the contents of every initially clean row. -/
theorem prepared (keys : Keys K x 0 h) :
    ∃ (t : Views) (e : Heap), e.objects.size = 4 ∧ Lengths t (2 * 2^h) ∧
      Separate t ∧ Clean t e x 1 0 h ∧ Rep t K e 1 x 0 h ∧
      ∀ w, 1 + Ram.LanguageCompiler.ArrayFunction.inputWordWidth
        (RamInput.words (data x h)) ≤ w →
        ArenaRep (RamInput.placement (data x h) w) (reserve h) (reserve h)
          e (RamInput.entry (data x h) w) :=
  ⟨views (data x h), Input.heap (data x h), rfl, lengths, separate _, clean x h,
    represented keys, fun _ base => arena base⟩

/-- Largest scalar supplied by the host across its requests. -/
def requestMax : List Cut → Nat
  | [] => 0
  | u :: rest => max (max u.lo (max u.hi u.cap)) (requestMax rest)

private theorem request_fits {u : Cut} (mem : u ∈ us) (small : requestMax us < 2^w) :
    u.lo < 2^w ∧ u.hi < 2^w ∧ u.cap < 2^w := by
  induction us with
  | nil => simp at mem
  | cons v vs ih =>
    rw [requestMax, max_lt_iff, max_lt_iff, max_lt_iff] at small
    rcases List.mem_cons.mp mem with rfl | tail
    · exact small.1
    · exact ih tail small.2

/-- Bound code addresses, occupied space, products and request fields
before running the program. The preloaded input also has its standard
representation width requirement. -/
def largest (K h : Nat) (us : List Cut) :=
  max (lowerCode Beats.program Beats.chminId).length
    (max (storage (reserve h) h) (max (K * 2^h) (requestMax us)))

def sufficient (x : Nat → Nat) (K h : Nat) (us : List Cut) :=
  max (1 + Ram.LanguageCompiler.ArrayFunction.inputWordWidth (RamInput.words (data x h)))
    (Nat.log2 (largest K h us) + 1)

theorem footprint (h : Nat) :
    storage (reserve h) h ≤
      (8 + 2 * Ram.ABI.frameSize (programControl Beats.program)) * 2^h + 1 :=
  storage_linear h 1

private theorem arguments (room : 2 * 2^h < 2^w) (small : requestMax us < 2^w)
    (u : Cut) (mem : u ∈ us) : EnvFits w (rootArgs (views (data x h)) h u) := by
  have len : Lengths (views (data x h)) (2 * 2^h) := lengths
  obtain ⟨m, a, c, s⟩ := len
  obtain ⟨l, r, k⟩ := request_fits mem small
  have pos := Nat.two_pow_pos h
  unfold rootArgs
  ram_arguments

/-- Every sufficiently wide machine supports the whole batch. The caller
can take w = sufficient x K h us. No heap, representation, execution or
time bound is requested as input. -/
theorem run (keys : Keys K x 0 h) (positive : ∀ u ∈ us, 0 < u.cap)
    (wide : sufficient x K h us ≤ w) :
    ∃ q f z steps, Calls (views (data x h)) h (reserve h) (reserve h)
        (RamInput.placement (data x h) w) (Input.heap (data x h))
        (RamInput.entry (data x h) w) us q f z (sums x h us) steps ∧
      Rep (views (data x h)) K f 1 ((us.map Action.chmin).foldl Action.next x) 0 h ∧
      ArenaRep q (reserve h) (reserve h) f z ∧
      steps + toll * (2 * potential ((us.map Action.chmin).foldl Action.next x) 0 h) ≤
        toll * (us.length * (1 + 8*h) + 2 * potential x 0 h) + us.length * price 0 ∧
      steps ≤ toll * (8 * (2^h + us.length) * (1 + Nat.log 2 (2^h))) +
        us.length * price 0 := by
  obtain ⟨base, bits⟩ := max_le_iff.mp wide
  have allFit : largest K h us < 2^w :=
    Nat.lt_log2_self.trans_le (Nat.pow_le_pow_right (by decide) bits)
  rw [largest, max_lt_iff, max_lt_iff, max_lt_iff] at allFit
  obtain ⟨code, stack, prod, small⟩ := allFit
  have heap : reserve h < 2^w := (Nat.le_add_right _ _).trans_lt stack
  have room : 2 * 2^h < 2^w := by unfold reserve at heap; omega
  have cap : FunctionCapacity Beats.program Beats.chminId w (h+1) (reserve h) :=
    ⟨by omega, code, stack⟩
  exact (represented keys).sequence (separate _) room.le prod le_rfl cap (arena base)
    positive (arguments room small)

end Complexity.Examples.SegmentBeats.Initial

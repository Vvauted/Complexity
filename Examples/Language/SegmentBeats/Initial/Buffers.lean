/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Examples.Language.SegmentBeats.Initial.Layout
import Complexity.Computability.Ram.Compiler.Language.Program.ReservedBases
import Complexity.Computability.Ram.Compiler.Language.Program.ReservedInput

/-! # Four registered array inputs for a clean segment tree

The input convention appends a new object for each array, including
arrays with equal contents. The first word is reserved by the arena.
-/

namespace Complexity.Examples.SegmentBeats.Initial
open Complexity.Language Complexity.Language.Examples.SegmentBeats
open Complexity.Program Ram.LanguageCompiler

abbrev Columns := Array Nat × Array Nat × Array Nat × Array Nat

/-- One whole view per registered array, in source argument order. -/
def views (a : Columns) : Views :=
  let args := Input.args a
  ⟨args.head, args.tail.head, args.tail.tail.head, args.tail.tail.tail.head⟩

theorem separate (a : Columns) : Separate (views a) := by
  constructor <;> apply Or.inl
  · exact show (3 : Nat) ≠ 2 by decide
  · exact show (3 : Nat) ≠ 1 by decide
  · exact show (3 : Nat) ≠ 0 by decide
  · exact show (2 : Nat) ≠ 1 by decide
  · exact show (2 : Nat) ≠ 0 by decide
  · exact show (1 : Nat) ≠ 0 by decide

theorem contents (a : Columns) :
    (views a).mx.Contents (Input.heap a) a.1 ∧
    (views a).snd.Contents (Input.heap a) a.2.1 ∧
    (views a).cnt.Contents (Input.heap a) a.2.2.1 ∧
    (views a).sm.Contents (Input.heap a) a.2.2.2 :=
  Input.represented a

def column (n : Nat) (rows : Nat → Stats) (field : Stats → Nat) : Array Nat :=
  Array.ofFn fun i : Fin n => field (rows i.val)

/-- The four concrete arrays include the unused slot zero. -/
def columns (n : Nat) (rows : Nat → Stats) : Columns :=
  (column n rows Stats.top, column n rows Stats.second,
    column n rows Stats.count, column n rows Stats.total)

variable {n i h K w : Nat} {rows : Nat → Stats} {x : Nat → Nat}

private theorem readColumn {buf : Buffer .nat} {e : Heap} {field : Stats → Nat}
    (obs : buf.Contents e (column n rows field)) (hi : i < n) :
    e.read buf i = .ok (field (rows i)) := by
  simpa only [column, Array.getElem_ofFn] using
    obs.read (index := i) (by simpa only [column, Array.size_ofFn] using hi)

theorem row (hi : i < n) :
    Row (views (columns n rows)) (Input.heap (columns n rows)) i (rows i) := by
  obtain ⟨a, b, c, d⟩ := contents (columns n rows)
  exact ⟨readColumn a hi, readColumn b hi, readColumn c hi, readColumn d hi⟩

def Lengths (t : Views) (n : Nat) :=
  t.mx.length = n ∧ t.snd.length = n ∧ t.cnt.length = n ∧ t.sm.length = n

theorem lengths : Lengths (views (columns n rows)) n := by
  change (column n rows Stats.top).size = n ∧ (column n rows Stats.second).size = n ∧
    (column n rows Stats.count).size = n ∧ (column n rows Stats.total).size = n
  simp [column]

/-- Four arrays of 2*n cells plus one reserved word. -/
def reserve (h : Nat) := 8 * 2^h + 1

def data (x : Nat → Nat) (h : Nat) : Columns :=
  columns (2 * 2^h) (fill x 0 1 (fun _ => ⟨0, 0, 0, 0⟩) h)

theorem cursor (x : Nat → Nat) (h : Nat) : RamInput.cursor (data x h) = reserve h := by
  let a := data x h
  change a.2.2.2.size + 1 + a.2.2.1.size + a.2.1.size + a.1.size = _
  simp only [a, data, columns, column, Array.size_ofFn, reserve]
  omega

theorem clean (x : Nat → Nat) (h : Nat) :
    Clean (views (data x h)) (Input.heap (data x h)) x 1 0 h := by
  apply clean_of_fill (n := 2 * 2^h) (fun _ => ⟨0, 0, 0, 0⟩) (by decide) le_rfl
  exact fun _ _ hi => row hi

theorem represented (keys : Keys K x 0 h) :
    Rep (views (data x h)) K (Input.heap (data x h)) 1 x 0 h :=
  (clean x h).rep keys

/-- The actual input placement and entry fit precisely the reserved prefix. -/
theorem arena (base : 1 + Ram.LanguageCompiler.ArrayFunction.inputWordWidth
    (RamInput.words (data x h)) ≤ w) :
    ArenaRep (RamInput.placement (data x h) w) (reserve h) (reserve h)
      (Input.heap (data x h)) (RamInput.entry (data x h) w) := by
  rw [← cursor x]
  exact (RamInput.arena _ w base).at_cursor fun found _ => ReservedBases.base _ w found

end Complexity.Examples.SegmentBeats.Initial

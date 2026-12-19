/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Language.Eval.ViewStep
import Complexity.Language.Heap.UpdatedView

/-!
# Accessing a reader after writes through another view

Supply a reader observation, a bound for the requested index and a chain
of single-cell effects connecting the heaps. Separation or a known miss
keeps the original array. Otherwise the reader sees each absolute store
in execution order. The final equality checks which witness was chosen.
-/

namespace ComplexityDocs.Verification.ViewHistory

open Complexity.Language

variable (xs ys : Buffer .bool) (start mid gap finish : Heap)
  (a b d : Array Bool) (i j k : Nat) (hi : i < a.size) (hk : k < d.size)

/-! ## Preserving the reader -/

example (seen : ys.Contents start b) (_hj : j < b.size)
    (step : xs.CellUpdate start finish a i hi true) (apart : xs.Disjoint ys) :
    ∃ c : Array Bool, ∃ _hc : j < c.size, ys.Contents finish c ∧ c = b := by
  view_access
  rfl

example (seen : ys.Contents start b) (_hj : j < b.size)
    (step : xs.CellUpdate start finish a i hi true) (apart : ys.Disjoint xs) :
    ∃ c : Array Bool, ∃ _hc : j < c.size, ys.Contents finish c ∧ c = b := by
  view_access
  rfl

-- The views overlap, but the first destination misses. Only the second store matters.
example (seen : ys.Contents start b) (hj : j < b.size)
    (_overlap : ¬ xs.Disjoint ys)
    (first : xs.CellUpdate start mid a i hi true)
    (miss : xs.object ≠ ys.object ∨ xs.offset + i < ys.offset ∨
      ys.offset + ys.length ≤ xs.offset + i)
    (second : xs.CellUpdate mid finish d k hk false) :
    ∃ c : Array Bool, ∃ _hc : j < c.size, ys.Contents finish c ∧
      c = xs.afterStore k false ys b := by
  view_access
  rfl

/-! ## Possible aliases and current observations -/

-- The bound can refer to the original array or to the reader's length.
example (seen : ys.Contents start b) (hj : j < b.size)
    (step : xs.CellUpdate start finish a i hi true) :
    ∃ c : Array Bool, ∃ _hc : j < c.size, ys.Contents finish c ∧
      c = xs.afterStore i true ys b := by
  view_access
  rfl

example (seen : ys.Contents start b) (hj : j < ys.length)
    (step : xs.CellUpdate start finish a i hi true) :
    ∃ c : Array Bool, ∃ _hc : j < c.size, ys.Contents finish c ∧
      c = xs.afterStore i true ys b := by
  view_access
  rfl

-- Isolate bound recovery from history search.
example (seen : ys.Contents finish (xs.afterStore i true ys b)) (hj : j < b.size) :
    ∃ c : Array Bool, ∃ _hc : j < c.size, ys.Contents finish c ∧
      c = xs.afterStore i true ys b := by
  view_access
  rfl

example (seen : ys.Contents start b) (hj : j < b.size)
    (first : xs.CellUpdate start mid a i hi true)
    (second : xs.CellUpdate mid finish d k hk false) :
    ∃ c : Array Bool, ∃ _hc : j < c.size, ys.Contents finish c ∧
      c = xs.afterStore k false ys (xs.afterStore i true ys b) := by
  fail_if_success
    have : ∃ c : Array Bool, ∃ _hc : j < c.size, ys.Contents finish c ∧ c = b := by
      view_access
      rfl
  view_access
  rfl

-- Even a more recent hypothesis about the old heap must not displace a current view.
example (_current : ys.Contents finish d) (_valid : j < d.size)
    (_seen : ys.Contents start b) (_hj : j < b.size)
    (_step : xs.CellUpdate start finish a i hi true) :
    ∃ c : Array Bool, ∃ _hc : j < c.size, ys.Contents finish c ∧ c = d := by
  fail_if_success
    have : ∃ c : Array Bool, ∃ _hc : j < c.size, ys.Contents finish c ∧ true = false := by
      view_access
      rfl
  view_access
  rfl

/-! ## Missing evidence

Keep the missing fact inside a conjunction until after the failed search.
The fallback proof supplies it explicitly.
-/

example (_seen : ys.Contents start b) (hj : j < b.size)
    (_first : xs.CellUpdate start mid a i hi true)
    (last : xs.CellUpdate gap finish d k hk false) (packed : ys.Contents gap b ∧ True) :
    ∃ c : Array Bool, ∃ _hc : j < c.size, ys.Contents finish c ∧ True := by
  fail_if_success view_access
  obtain ⟨current, bound⟩ := last.contents_after_at packed.1 hj
  exact ⟨_, bound, current, trivial⟩

-- Neither edge of this cycle connects to the observed heap.
example (_seen : ys.Contents start b) (hj : j < b.size)
    (_forward : xs.CellUpdate mid finish a i hi true)
    (_back : xs.CellUpdate finish mid d k hk false) (packed : ys.Contents finish b ∧ True) :
    ∃ c : Array Bool, ∃ _hc : j < c.size, ys.Contents finish c ∧ True := by
  fail_if_success view_access
  exact ⟨b, hj, packed.1, trivial⟩

-- Reaching the intermediate heap does not establish contents at a later target.
example (_seen : ys.Contents start b) (hj : j < b.size)
    (_step : xs.CellUpdate start mid a i hi true) (_apart : xs.Disjoint ys)
    (packed : ys.Contents finish b ∧ True) :
    ∃ c : Array Bool, ∃ _hc : j < c.size, ys.Contents finish c ∧ True := by
  fail_if_success view_access
  exact ⟨b, hj, packed.1, trivial⟩

-- A final observation cannot be transported backwards to the entry heap.
example (_seen : ys.Contents finish b) (hj : j < b.size)
    (_step : xs.CellUpdate start finish a i hi true) (packed : ys.Contents start b ∧ True) :
    ∃ c : Array Bool, ∃ _hc : j < c.size, ys.Contents start c ∧ True := by
  fail_if_success view_access
  exact ⟨b, hj, packed.1, trivial⟩

example (seen : ys.Contents start b) (_wrong : i < b.size)
    (step : xs.CellUpdate start finish a i hi true) (packed : j < b.size ∧ True) :
    ∃ c : Array Bool, ∃ _hc : j < c.size, ys.Contents finish c ∧ True := by
  fail_if_success view_access
  have current : ys.Contents finish (xs.afterStore i true ys b) := step.contents_after seen
  fail_if_success view_access
  exact ⟨_, (step.contents_after_at seen packed.1).2, current, trivial⟩

end ComplexityDocs.Verification.ViewHistory

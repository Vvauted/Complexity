/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Examples.Language.DependentCalls
import Complexity.Language.Heap.ReadOption

/-!
# A table selects the next scan length

The first pair of scans returns an index into a table of prefix lengths.
Only the selected length must fit the next scan. All reads use the same
heap, so the table and data views may overlap.
-/

namespace WorkDepth
open Complexity.Language Ram.LanguageCompiler

source_program Cascade importing Wrapper where
  def scanNext (xs : Buffer Nat) (ys : Buffer Nat) (prefixes : Buffer Nat)
      (us : Buffer Nat) (vs : Buffer Nat) (key : Nat) (len : Nat) : Nat := do
    let hits ← Wrapper.scan xs ys key len
    let nextLen ← prefixes.get hits
    let result ← Wrapper.scan us vs key nextLen
    return result

variable (a b table c d : Array Nat) (key len m : Nat)

/-- Matching suffix length returned by the second count of a pair. -/
abbrev hit := run b key (run a key len)

/-- The first result selects an existing table entry valid for the next pair. -/
def cascadeReady (xs ys prefixes us vs : Buffer .nat) (k n : Nat) (h : Heap) : Prop :=
  ready a b key len xs ys k n h ∧ prefixes.Contents h table ∧
  table[hit a b key len]? = some m ∧ ready c d key m us vs k m h

/-- The selected scan returns its matching length and preserves the initial heap. -/
theorem cascadeTotal :
    Cascade.scanNext_contract (cascadeReady a b table c d key len m)
      (fun _ _ _ _ _ _ _ h result finish => result = hit c d key m ∧ finish = h) := by
  apply (Cascade.scanNext_total_iff _ _).mpr
  rintro xs ys prefixes us vs k n h ⟨left, seen, selected, right⟩
  obtain ⟨first, middle, e1, h1, hm⟩ :=
    (Wrapper.scan_total_iff _ _).mp (scanTotal a b key len) xs ys k n h left
  subst first middle
  have loaded : h.read prefixes (run b key (run a key len)) = .ok m :=
    seen.read_of_getElem?_eq_some selected
  obtain ⟨second, finish, e2, h2, hf⟩ :=
    (Wrapper.scan_total_iff _ _).mp (scanTotal c d key m) us vs k m h right
  refine ⟨second, finish, ?_, h2, hf⟩
  rw [Cascade.scanNext_eq]
  simp [source_eval, e1, loaded, e2]

/-- The first contract and the observed table determine the second input. -/
noncomputable def cascadeBudget :
    FunctionBudgetOn Cascade.program Cascade.scanNextId
      (Cascade.scanNext_onArgs (cascadeReady a b table c d key len m)) :=
  function_budget% Cascade.program Cascade.scanNextId on
    (Cascade.scanNext_onArgs (cascadeReady a b table c d key len m))
    using [(scanBounds a b key len, scanTotal a b key len),
           (scanBounds c d key m, scanTotal c d key m)]
    via Cascade.imports.Wrapper.embedding

/-- One imported pair of scans, including its invocation at the relocated index. -/
abbrev scanCharge :=
  callCost Cascade.program (Cascade.imports.Wrapper.map.toFun Wrapper.scanId)
    (countWork (run a key len) + countWork (hit a b key len) + 4 + 2)

/-- The enclosing call holds one frame throughout its two internal counts. -/
abbrev scanLevels := max (run a key len + 1) (hit a b key len + 1) + 1

/-- The two calls reuse capacity. The table read contributes work between them. -/
theorem cascadeBounds :
    FunctionWorkDepth Cascade.program Cascade.scanNextId
      (Cascade.scanNext_onArgs (cascadeReady a b table c d key len m))
      (fun _ _ => scanCharge a b key len + (readCodeSize + (scanCharge c d key m + 4)) + 2)
      (fun _ _ => max (scanLevels a b key len) (scanLevels c d key m)) :=
  (cascadeBudget a b table c d key len m).property

-- A selected entry at an unrelated address cannot justify the second prefix.
#guard_msgs (drop info) in
#check_failure
  function_budget% Cascade.program Cascade.scanNextId on
    (Cascade.scanNext_onArgs fun xs ys prefixes us vs k n h =>
      ready a b key len xs ys k n h ∧ prefixes.Contents h table ∧
      table[len]? = some m ∧ ready c d key m us vs k m h)
    using [(scanBounds a b key len, scanTotal a b key len),
           (scanBounds c d key m, scanTotal c d key m)]
    via Cascade.imports.Wrapper.embedding

end WorkDepth

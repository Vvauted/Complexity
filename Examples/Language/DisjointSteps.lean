/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Examples.Language.TraversalComposition
import Examples.Language.MapContract

/-!
# Measuring two local traversals of disjoint views

Both calls use the identity embedding. The first call supplies the frame
needed to read the second view on the intermediate heap, even for slices
of a single object.
-/

namespace Complexity.Language.Examples.Traversal

open Ram.LanguageCompiler

/-- Infer the core charge for both calls, sequencing and return. -/
def boundedMapPairCharge (a b : Array Nat) : { bound : Nat //
    ∀ {w capacity cursor : Nat} (xs ys : Buffer .nat) (limit : Nat) (heap : Heap),
      0 < w → xs.Contents heap a → ys.Contents heap b → xs.Disjoint ys →
      xs.length < 2 ^ w → ys.length < 2 ^ w → limit < 2 ^ w →
      (∀ i (hi : i < a.size), a[i] + 1 < 2 ^ w) →
      (∀ i (hi : i < b.size), b[i] + 1 < 2 ^ w) →
      ArenaReturns Implementation.program w capacity 2 Implementation.boundedMapPairBody
        ⟨Implementation.boundedMapPair_args xs ys limit, heap⟩ cursor cursor bound } := ⟨_, by
  intro w capacity cursor xs ys limit heap hw left right separated hx hy hl ha hb
  arena_invoke_fixed contract (mapContract hw a ha)
  intro _ middle post _
  have current : ys.Contents middle b := post.2 ys b separated right
  arena_invoke_fixed contract (mapContract hw b hb)
  intro _ finish _ _
  arena_return_step⟩

/-- The inferred charge depends only on the two sizes. It includes the
sequencing after each standalone call and the final unit return. -/
theorem boundedMapPairCharge_eq (a b : Array Nat) :
    (boundedMapPairCharge a b).val =
      callCost Implementation.program Implementation.boundedMapId (boundedMapBodyBound a.size) + 2 +
        (callCost Implementation.program Implementation.boundedMapId (boundedMapBodyBound b.size) +
          2 + (2 * fieldCount .unit + 2)) := rfl

/-- Attach the budget-free pair contract to the measured execution. Both
outputs and the outside frame describe the heap of that very return. -/
theorem boundedMapPair_measured {w capacity cursor : Nat} (hw : 0 < w)
    {xs ys : Buffer .nat} {a b : Array Nat} {heap : Heap} {limit : Nat}
    (left : xs.Contents heap a) (right : ys.Contents heap b) (separated : xs.Disjoint ys)
    (hx : xs.length < 2 ^ w) (hy : ys.length < 2 ^ w) (hl : limit < 2 ^ w)
    (ha : ∀ i (hi : i < a.size), a[i] + 1 < 2 ^ w)
    (hb : ∀ i (hi : i < b.size), b[i] + 1 < 2 ^ w) :
    ArenaMeasured Implementation.program w capacity 2 Implementation.boundedMapPairBody
      (fun finish control last steps =>
        control = .returned () ∧ last = cursor ∧ steps ≤ (boundedMapPairCharge a b).val ∧
        xs.Contents finish.heap (a.map fun x => min (x + 1) limit) ∧
        ys.Contents finish.heap (b.map fun x => min (x + 1) limit) ∧
        ∀ {kind : CellTy} (other : Buffer kind) (contents : Array (CellValue kind)),
          xs.Disjoint other → ys.Disjoint other →
          other.Contents heap contents → other.Contents finish.heap contents)
      ⟨Implementation.boundedMapPair_args xs ys limit, heap⟩ cursor := by
  have total := FunctionTotal.wp (boundedMapPair_total a b)
    (Implementation.boundedMapPair_args xs ys limit) heap ⟨left, right, separated⟩
  apply ArenaMeasured.of_totalWP_post total
  apply ArenaMeasured.mono_post ((boundedMapPairCharge a b).property
    xs ys limit heap hw left right separated hx hy hl ha hb)
  rintro finish _ _ _ ⟨value, rfl, rfl, cost⟩ result
  exact ⟨rfl, rfl, cost, result⟩

-- A nonempty view cannot supply its own separation premise.
example (xs : Buffer .nat) (nonempty : 0 < xs.length) : ¬ xs.Disjoint xs := by
  intro separated
  have outside := Set.disjoint_left.mp (separated.resolve_left (by simp))
  exact outside (a := xs.offset) ⟨le_rfl, by omega⟩ ⟨le_rfl, by omega⟩

end Complexity.Language.Examples.Traversal

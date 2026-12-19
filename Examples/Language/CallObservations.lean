import Examples.Language.MapContract
import Complexity.Computability.Ram.Compiler.Language.Arena.Measured.Resume
import Complexity.Computability.Ram.Compiler.Language.Program.WordHeadroom

/-!
# Raising a shared cap between in-place traversals

The second view receives one pass at the raised cap. The first receives
two passes, with a write to the disjoint view between them.
-/

namespace Complexity.Language.Examples.Traversal

open Ram.LanguageCompiler Complexity.Program

source_program Ramp importing Implementation where
  def sweep (xs : Buffer Nat) (ys : Buffer Nat) (cap : Nat) : Buffer Nat := do
    Implementation.boundedMap xs cap
    let next ← Implementation.increment cap
    Implementation.boundedMap ys next
    Implementation.boundedMap xs next
    return xs

/-- Both views are observed at the heap of the returned handle. -/
theorem sweep_total (a b : Array Nat) :
    Ramp.sweep_contract
      (fun xs ys _ heap => xs.Contents heap a ∧ ys.Contents heap b ∧ xs.Disjoint ys)
      (fun xs ys cap _ out finish => out = xs ∧
        xs.Contents finish ((a.map fun x => min (x + 1) cap).map fun x =>
          min (x + 1) (cap + 1)) ∧
        ys.Contents finish (b.map fun x => min (x + 1) (cap + 1))) := by
  apply (Ramp.sweep_total_iff _ _).mpr
  rintro xs ys cap heap ⟨left, right, sep⟩
  obtain ⟨first, run₁, updated, frame₁⟩ := boundedMap_eval_frame xs cap left
  obtain ⟨second, run₂, changed, frame₂⟩ :=
    boundedMap_eval_frame ys (cap + 1) (frame₁ ys b sep right)
  obtain ⟨finish, run₃, final, frame₃⟩ :=
    boundedMap_eval_frame xs (cap + 1) (frame₂ xs _ sep.symm updated)
  refine ⟨xs, finish, ?_, rfl, final, frame₃ ys _ sep changed⟩
  rw [Ramp.sweep_eq]
  simp only [increment_eval, ExceptT.bind, ExceptT.bindCont, ExceptT.pure, ExceptT.mk,
    Bind.bind, Pure.pure, StateT.bind, StateT.pure, run₁, run₂, run₃, Part.bind_some]

/-- Infer the body budget before choosing the cap, views, heap or machine. -/
def sweepCharge (a b : Array Nat) : { bound : Nat //
    ∀ {w capacity cursor : Nat} (xs ys : Buffer .nat) (cap : Nat) (heap : Heap),
      xs.Contents heap a → ys.Contents heap b → xs.Disjoint ys →
      xs.length < 2 ^ w → ys.length < 2 ^ w → cap + 1 < 2 ^ w →
      (∀ i (hi : i < a.size), a[i] + 1 < 2 ^ w) →
      (∀ i (hi : i < b.size), b[i] + 1 < 2 ^ w) →
      ArenaReturns Ramp.program w capacity 2 Ramp.sweepBody
        ⟨Ramp.sweep_args xs ys cap, heap⟩ cursor cursor bound } := ⟨_, by
  intro w capacity cursor xs ys cap heap left right sep hx hy room ha hb
  have hw : 0 < w := by
    by_contra! zero
    simp [show w = 0 by omega] at room
  apply ArenaReturns.mono
  arena_invoke_fixed contract (mapContract hw a ha) via Ramp.imports.Implementation.embedding
  arena_resume as unit₁ first post₁ fits₁
  have other := post₁.2 ys b sep right
  arena_invoke_fixed contract
    (FixedContract.mk (increment_realizable (w := w)) increment_total increment_costBound)
    via Ramp.imports.Implementation.embedding
  arena_resume
  arena_invoke_fixed contract (mapContract hw b hb) via Ramp.imports.Implementation.embedding
  arena_resume as unit₂ second post₂ fits₂
  have again := post₂.2 xs _ sep.symm post₁.1
  arena_invoke_fixed contract (mapContract hw (a.map fun x => min (x + 1) cap)
    (map_succ_lt_of_le room fun _ _ => Nat.min_le_right _ _))
    via Ramp.imports.Implementation.embedding
  arena_resume
  simp only [Array.size_map]
  exact Nat.le_refl _⟩

/-- Three standalone calls, one value call and the returned buffer descriptor. -/
theorem sweepCharge_eq (a b : Array Nat) :
    (sweepCharge a b).val =
      let pass := fun n => callCost Ramp.program
        (Ramp.imports.Implementation.map.toFun Implementation.boundedMapId) (boundedMapBodyBound n)
      pass a.size + 2 +
        (callCost Ramp.program (Ramp.imports.Implementation.map.toFun Implementation.incrementId) 10 +
          (pass b.size + 2 + (pass a.size + 2 + (2 * fieldCount (.buffer .nat) + 2)))) := rfl

/-- The same measured return witnesses both updates and the price. -/
theorem sweep_measured {w capacity cursor : Nat} {a b : Array Nat}
    {xs ys : Buffer .nat} {cap : Nat} {heap : Heap}
    (left : xs.Contents heap a) (right : ys.Contents heap b) (sep : xs.Disjoint ys)
    (hx : xs.length < 2 ^ w) (hy : ys.length < 2 ^ w) (room : cap + 1 < 2 ^ w)
    (ha : ∀ i (hi : i < a.size), a[i] + 1 < 2 ^ w)
    (hb : ∀ i (hi : i < b.size), b[i] + 1 < 2 ^ w) :
    ArenaMeasured Ramp.program w capacity 2 Ramp.sweepBody
      (fun finish control last steps =>
        control = .returned xs ∧ last = cursor ∧ steps ≤ (sweepCharge a b).val ∧
        xs.Contents finish.heap ((a.map fun x => min (x + 1) cap).map fun x =>
          min (x + 1) (cap + 1)) ∧
        ys.Contents finish.heap (b.map fun x => min (x + 1) (cap + 1)))
      ⟨Ramp.sweep_args xs ys cap, heap⟩ cursor := by
  have total := FunctionTotal.wp (sweep_total a b)
    (Ramp.sweep_args xs ys cap) heap ⟨left, right, sep⟩
  apply ArenaMeasured.of_totalWP_post total
  apply ArenaMeasured.mono_post ((sweepCharge a b).property
    xs ys cap heap left right sep hx hy room ha hb)
  rintro finish _ _ _ ⟨value, rfl, rfl, cost⟩ ⟨eq, observations⟩
  exact ⟨congrArg Control.returned eq, rfl, cost, observations⟩

end Complexity.Language.Examples.Traversal

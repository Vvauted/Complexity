import Complexity.Computability.Ram.Compiler.Language.Arena.LaunchInputs

/-!
# Checking preloaded arguments

A caller adds an optional pair of a Boolean view and a count to an arbitrary
environment. The count need not be the view length. Keep the tail abstract
and supply its two certificates separately.

Import `Complexity.Computability.Ram.Compiler.Language.Arena.LaunchInputs`
and run `arena_launch` on a `FunctionArenaLaunch` goal or directly on
`Env.Rooted`, `EnvFits`, `ValueRooted` or `ValueFits`. Split a conjunction
first. Inspect the remaining goals at the selected heap and width.
With `growth : old.ShapeExtends heap`, the tactic can transport the slot
witness from `old` to `heap`. Check contents separately.
-/

namespace ComplexityDocs.LaunchInputs

open Complexity.Language Ram Ram.LanguageCompiler

variable {Γ : List Ty} {w n : Nat} {view : Buffer .bool} {tail : Env Γ} {heap : Heap}

private def packet (view : Buffer .bool) (n : Nat) (tail : Env Γ) :
    Env (.option (.prod (.buffer .bool) .nat) :: Γ) :=
  Env.cons (τ := .option (.prod (.buffer .bool) .nat)) (some (view, n)) tail

/-- A successful view check supplies the root at this heap.
The tag, view length and count each need space in a word. -/
theorem packetInputs (valid : view.Valid heap) (roots : tail.Rooted heap)
    (fits : EnvFits w tail) (positive : 0 < w) (size : view.length < 2 ^ w)
    (count : n < 2 ^ w) :
    (packet view n tail).Rooted heap ∧ EnvFits w (packet view n tail) := by
  constructor <;> arena_launch

/-! Remove one fact at a time. Each retry uses the same goal and restores
only the missing premise. A root on an earlier heap needs transport. -/

theorem transferRoot {old : Heap} (valid : view.Valid old)
    (growth : old.ShapeExtends heap) (roots : tail.Rooted heap) (n : Nat) :
    (packet view n tail).Rooted heap := by
  fail_if_success
    clear growth
    solve | arena_launch
  arena_launch

/-- A root for the new head says nothing about the suspended bindings. -/
theorem tailRoots (valid : view.Valid heap) (roots : tail.Rooted heap) (n : Nat) :
    (packet view n tail).Rooted heap := by
  fail_if_success
    clear roots
    solve | arena_launch
  arena_launch

/-- A length bound cannot discharge the independent count. -/
theorem countRange (fits : EnvFits w tail) (positive : 0 < w)
    (size : view.length < 2 ^ w) (count : n < 2 ^ w) :
    EnvFits w (packet view n tail) := by
  fail_if_success
    clear count
    solve | arena_launch
  arena_launch

/-- Even complete input and arena evidence leaves the compiled function's
code and stack capacity to the caller. -/
theorem preloaded {sigs : List Signature} {p : Complexity.Language.Program sigs}
    {fn : Fin sigs.length} {depth limit cursor : Nat} {place : Nat → Word w}
    {args : Env (sigs[fn.val]'fn.isLt).params} {entry : Source.State w}
    (fits : EnvFits w args) (roots : args.Rooted heap)
    (arena : ArenaRep place cursor limit heap entry)
    (capacity : FunctionCapacity p fn w depth limit) :
    FunctionArenaLaunch p fn depth limit place args heap cursor entry := by
  fail_if_success
    clear capacity
    solve | arena_launch
  arena_launch

/-- Slot zero exists and the view length fits, but a natural array cannot
be read as a Boolean array, even with the same offset and extent. -/
theorem wrongCellType :
    ∃ (h : Heap) (b : Buffer .bool),
      ValueRooted h (τ := .buffer .bool) b ∧
      ValueFits 1 (τ := .buffer .bool) b ∧ ¬ b.Valid h := by
  refine ⟨⟨#[.buffer .nat #[0]]⟩, ⟨0, 0, 1⟩, ?_, ?_, ?_⟩
  · exact Nat.zero_lt_one
  · exact Nat.lt_succ_self 1
  · rintro ⟨values, found, _⟩
    change (none : Option (Array Bool)) = some values at found
    contradiction

end ComplexityDocs.LaunchInputs

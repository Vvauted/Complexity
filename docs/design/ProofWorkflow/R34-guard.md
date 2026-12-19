# R34 launch boundaries

## Design and freeze

The boundary author checks an optional pair over a symbolic tail and an
independent signature-indexed launch. The coordinator supplies the driver.
The planning split is 25% heap/frame, 25% fact reuse, 20% call composition,
15% control flow, 10% bounds, 5% diagnostics/docs. This slice emphasizes
reuse at call entry and diagnostic precision. No algorithm or budget changes.

The baseline used only library declarations and the required project notes.
The initial constructor, simp and ram_arguments proof passed. One simp call
also closed both conjuncts, so that stronger version is frozen below. Direct
locked WSL Lean -j2 passed without Lean warnings. A separate stdin check
found only propext, Classical.choice and Quot.sound across the six theorems.
Removing the negative guards in a diagnostic stdin run exposed exactly
`view.Rooted heap`, `tail.Rooted heap`, `n < 2 ^ w` and
`FunctionCapacity p fn w depth limit` as the respective missing obligations.
The concrete type mismatch is proved independently of tactic failure.

## Frozen baseline before driver import

```lean
import Complexity.Computability.Ram.Compiler.Language.Arena.FunctionExecution
import Complexity.Computability.Ram.Compiler.Language.ArgumentTactic

/-!
# Checking preloaded arguments

A caller adds an optional pair of a Boolean view and a count to an arbitrary
environment. The count need not be the view length. Keep the tail abstract
and supply its two certificates separately.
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
  simp [packet, valid.rooted, roots, fits, size, count, Nat.one_lt_two_pow positive.ne']

/-! Remove one fact at a time. Each retry uses the same goal and restores
only the missing premise. A root on an earlier heap needs transport. -/

theorem transferRoot {old : Heap} (valid : view.Valid old)
    (growth : old.ShapeExtends heap) (roots : tail.Rooted heap) (n : Nat) :
    (packet view n tail).Rooted heap := by
  fail_if_success
    clear growth
    solve | simp_all [packet]
  simp [packet, valid.rooted.mono growth, roots]

/-- A root for the new head says nothing about the suspended bindings. -/
theorem tailRoots (valid : view.Valid heap) (roots : tail.Rooted heap) (n : Nat) :
    (packet view n tail).Rooted heap := by
  fail_if_success
    clear roots
    solve | simp_all [packet, valid.rooted]
  simp [packet, valid.rooted, roots]

/-- A length bound cannot discharge the independent count. -/
theorem countRange (fits : EnvFits w tail) (positive : 0 < w)
    (size : view.length < 2 ^ w) (count : n < 2 ^ w) :
    EnvFits w (packet view n tail) := by
  unfold packet
  fail_if_success
    clear count
    solve | ram_arguments
  ram_arguments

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
    solve | constructor <;> assumption
  exact ⟨capacity, fits, roots, arena⟩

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
```

## driver34a first replay and review

The first locked WSL replay passed with all statements unchanged. It used
`constructor <;> arena_launch` on the pair, `solve | arena_launch` inside
each guard and `arena_launch` for each retry. The transfer retry initially
kept `have root := valid.rooted.mono growth`. The counterexample was unchanged.
An independent stdin run without guard rollback showed these exact goals.

| Removed | Remaining goal | Evidence still available |
| --- | --- | --- |
| growth | `view.Rooted heap` | `view.Rooted old` |
| roots | `tail.Rooted heap` | `view.Rooted heap` |
| count | `n < 2 ^ w` | positive width, length bound, tail fit |
| capacity | `FunctionCapacity p fn w depth limit` | fits, roots and arena |

Dropping the manual transport line also passed with growth present.
The final guide passed direct Lean and a separate stdin axioms check.
`countRange` and `wrongCellType` use only propext. The other four use
propext, Classical.choice and Quot.sound. No additional proof adapters
were needed on either side. The private packet is the fixed input definition.

Both strongest baseline and replay take one line for the complete packet.
The gain is avoiding a simp list with explicit root and tag derivations,
explicit packet unfolding for ram_arguments, and launch field ordering.
The author still supplies the actual heap relation, tail evidence, ranges,
arena and capacity. This checks entry only. The launch has abstract arguments
and does not certify a particular callee or execution. A useful follow-up
would test diagnostics for several missing fields at once, including an
unknown option branch.

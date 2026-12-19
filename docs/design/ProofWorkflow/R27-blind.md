# R27 blind validation · guarded link repair

## Frozen before compilation

One author chose the client, checked the old route and then replayed against
the frozen objects. The entry cell gives a link x. Below cap, install the
successor at x and follow that successor in the resulting heap. Otherwise
return the old link. No separation of i from either cell. No assumption
that all three accesses succeed on arbitrary inputs.

Require fixed-cursor readiness for every supplied successful execution,
including arbitrary final state and control. Also try the corresponding
PathReady judgment with only the five range premises. Count complete
closure by arena_path separately from residual goals. Drop firstFit,
nextFit and hc separately. In the missing nextFit probe supply only an
entry-heap range at every index instead of a post-write range (a test of
automatic transport, not logical impossibility). Also test deletion alone.
Require nonclosure on genuinely insufficient inputs. Inspect axioms of
completed proofs. No per-client changes to the driver or program.

## Old interface

```lean
import Complexity.Language.Syntax
import Complexity.Computability.Ram.Compiler.Language.Arena.ReadyStep

namespace Complexity.Language.BlindHop
open Ram.LanguageCompiler

source_program Hop where
  def hop (xs : Buffer Nat) (i : Nat) (cap : Nat) : Nat := do
    let x ← xs.get i
    if x < cap then
      let j := x + 1
      xs.set x j
      let y ← xs.get j
      return y
    else
      return x

variable {w limit depth cursor i cap : Nat} {xs : Buffer .nat} {h : Heap}
    {finish : State [.buffer .nat, .nat, .nat]} {control : Control .nat}
    (run : Exec Hop.program Hop.hopBody ⟨Hop.hop_args xs i cap, h⟩ finish control)
    (ok : control.Satisfies (fun _ => True) (fun _ _ => True) finish)
    (hw : 0 < w) (len : xs.length < 2 ^ w) (hc : cap < 2 ^ w)
    (firstFit : ∀ x, h.read xs i = .ok x → x < 2 ^ w)
    (nextFit : ∀ (x : Nat) (k : Heap) y, h.write xs x (x + 1) = .ok k →
      k.read xs (x + 1) = .ok y → y < 2 ^ w)

include ok hw len hc firstFit nextFit in
theorem baseline : ArenaReady run w limit depth cursor cursor := by
  arena_ready
  intro x readX after body success
  have hx := firstFit x readX
  refine ⟨hx, ?_⟩
  arena_ready_step
  · arena_ready
  arena_ready_step
  case iteFalse => arena_ready
  case iteTrue test tail =>
    change decide (x < cap) = true at test
    have hj : x + 1 < 2 ^ w := Nat.lt_of_le_of_lt (of_decide_eq_true test) hc
    arena_ready
    intro y readY last rest good
    have hy := nextFit x _ y (by assumption) readY
    exact ⟨hy, by arena_ready⟩

#print axioms baseline
```

The baseline compiled in the private pinned cache before adding the frozen
objects. The frontend required separate typed binders for i and cap, the
only syntax correction. Plain arena_ready stopped at the first read callback.
After exposing the guard, unrestricted traversal left the addition bound,
the stored word and the second callback. The completed proof above has
two five-binder introductions, two range specializations, two explicit
structural steps and one guard conversion with a successor bound. The old
pass found both index bounds and threaded the heap. The second specialization
selects the actual write by assumption. Zero private adapters. Axioms
reported for baseline were propext and Quot.sound.

## Frozen replay

For baseline alone use the first block. For replay insert the following
import above the namespace and append the last block to the baseline.
The disjunctions give the rejection probes a trivial exit after testing
full closure of the left goal. They prove no semantic negation.

```lean
import Complexity.Computability.Ram.Compiler.Language.Arena.PathTactic
```

```lean
include ok hw len hc firstFit nextFit in
theorem replay : ArenaReady run w limit depth cursor cursor := by
  arena_path
  all_goals first | (apply firstFit; assumption) | apply nextFit <;> assumption

include hw len hc firstFit nextFit in
theorem conditional : PathReady Hop.program w limit depth Hop.hopBody
    ⟨Hop.hop_args xs i cap, h⟩ cursor := by
  arena_path
  all_goals first | (apply firstFit; assumption) | apply nextFit <;> assumption

#print axioms replay
#print axioms conditional

include ok hw len hc firstFit nextFit in
example : ArenaReady run w limit depth cursor cursor ∨ True := by
  clear firstFit
  fail_if_success (left; arena_path; done)
  fail_if_success
    left
    arena_path
    all_goals try (apply nextFit <;> assumption)
    done
  right
  trivial

include ok hw len hc firstFit nextFit in
example : ArenaReady run w limit depth cursor cursor ∨ True := by
  clear nextFit
  fail_if_success (left; arena_path; done)
  fail_if_success
    left
    arena_path
    all_goals try ((apply firstFit; assumption))
    done
  right
  trivial

include ok hw len hc firstFit nextFit in
example : ArenaReady run w limit depth cursor cursor ∨ True := by
  clear hc
  fail_if_success (left; arena_path; done)
  fail_if_success
    left
    arena_path
    all_goals try (first | (apply firstFit; assumption) | apply nextFit <;> assumption)
    done
  right
  trivial

include ok hw len hc firstFit nextFit in
example (_old : ∀ (j : Nat) y, h.read xs j = .ok y → y < 2 ^ w)
    : ArenaReady run w limit depth cursor cursor ∨ True := by
  clear nextFit
  fail_if_success (left; arena_path; done)
  fail_if_success
    left
    arena_path
    all_goals try (first | (apply firstFit; assumption) | (apply _old; assumption))
    done
  right
  trivial

end Complexity.Language.BlindHop
```

## Results

First run with the frozen objects, before any manual completion: remove
only the single two-space-indented `all_goals` line immediately following
each positive `arena_path` above to reproduce. Lean exited 1 with
`unsolved goals` for both replay and conditional. Each left five
`loaded✝ < 2 ^ w` goals. For PathReady these were:

| Case | Value |
| --- | --- |
| ready.left | x at load |
| ready.right.fits.left | x at comparison |
| ready.right.ready.onTrue.ready.ready.ready.left | y at load |
| ready.right.ready.onTrue.ready.ready.ready.right.fits | y at return |
| ready.right.ready.onFalse.fits | x at return |

The exact execution added one outer `ready.` prefix. The y context had
the entry read, x < cap, the successful write into a named intermediate
heap, its object-count equality, the read from that heap and the two
read-index bounds. The false case kept ¬ x < cap. Neither positive closed
unaided. Axiom output for declarations with elaboration errors was discarded.

**Manual completion on identical inputs.** One line per theorem applies
the two supplied range laws using the preserved equations. No private
lemmas, changes to the program or stronger hypotheses. No manual traversal,
guard conversion, successor arithmetic, local projections or introductions
remain. The five repeated specializations are handled by that line.
All four omissions resisted both bare closure and closure with the
remaining read laws. In particular, a bound on every old cell cannot
directly specialize to a read from the new heap. Since x differs from
x + 1, a separate preservation argument could justify that case.
These are nonclosure probes only. For intuition at width two with length
three and i = 0, a first cell of 4 can violate firstFit on the false
path with cap 1. Cells [0, 4, 0] with cap 1 can violate nextFit.
A cap of 4 itself exceeds the word even with all cells initially zero.

**Reproduction.** In the private WSL cache use Blind.lean assembled as
above. Before replay only, copy the frozen cache with
`rsync -a "$HOME/complexity-loop-night/driver27a/.lake/" .lake/`.
Run each version separately from the scratch root.

```sh
export LEAN_NUM_THREADS=1 LEAN_PATH="$(lake env printenv LEAN_PATH)"
flock "$HOME/.complexity-loop-build.lock" lean -j2 -o .lake/build/lib/lean/Blind.olean Blind.lean
```

Final exit 0 without warnings. Each of baseline, replay and conditional
reported exactly `[propext, Quot.sound]`. The probes use try on residual
goals so done checks full closure even when one specialization fails.

This checks word readiness conditional on success. The author still owns
the numeric and heap contracts. No existence, postcondition, time or space
claim follows here. A separate validation could measure reuse of a proved
frame across overlapping views. The priority reference remains 25% memory,
25% shared facts, 20% calls, 15% control, 10% bounds and 5% diagnostics.
This isolated check concentrates on shared execution facts and word bounds
as scoped in R27.

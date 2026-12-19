# R34 independent review

## Baseline

```lean
import Complexity.Computability.Ram.Compiler.Language.Arena.LaunchTotal
open Complexity.Language Ram.LanguageCompiler
namespace TicketReview

def packet : Ty := .option (.prod (.buffer .nat) .nat)

def ticket (b : Buffer .nat) (n : Nat) : Value packet := some (b, n)

def inputs (b : Buffer .nat) (n : Nat) : Env [packet, .buffer .nat] :=
  Env.cons (τ := packet) (ticket b n)
    (Env.cons (τ := .buffer .nat) b Env.empty)

variable (b : Buffer .nat) (n w : Nat) (h old : Heap)

theorem accept (hv : b.Valid h) (hw : w ≠ 0) (hl : b.length < 2 ^ w)
    (hn : n < 2 ^ w) :
    (inputs b n).Rooted h ∧ EnvFits w (inputs b n) := by
  constructor
  · simp [inputs, ticket, packet, Env.Rooted.cons_iff, Env.Rooted.empty,
      ValueRooted, hv.rooted]
  · simp [inputs, ticket, packet, EnvFits.cons_iff, EnvFits.empty,
      ValueFits, hw, hl, hn]

theorem lateWord (hw : w ≠ 0) (hl : b.length < 2 ^ w)
    (later : Unit → n < 2 ^ w) :
    ValueFits w (τ := packet) (ticket b n) := by
  simp [ticket, packet, ValueFits, hw, hl]
  guard_target = n < 2 ^ w
  exact later ()

theorem lateRoot (hv : b.Valid old) (transfer : b.Rooted old → b.Rooted h) :
    ValueRooted h (τ := packet) (ticket b n) := by
  simp [ticket, packet, ValueRooted]
  guard_target =ₛ b.Rooted h
  exact transfer hv.rooted

theorem overflow : ¬ ValueFits w (τ := packet) (ticket b (2 ^ w)) := by
  simp [ticket, packet, ValueFits]

theorem absent (gone : ¬ b.Rooted h) :
    ¬ ValueRooted h (τ := packet) (ticket b n) := by
  simp [ticket, packet, ValueRooted, gone]

#print axioms accept
#print axioms lateWord
#print axioms lateRoot
#print axioms overflow
#print axioms absent
end TicketReview
```

## First replay

```lean
import Complexity.Computability.Ram.Compiler.Language.Arena.LaunchInputs
open Complexity.Language Ram.LanguageCompiler
namespace TicketReview

def packet : Ty := .option (.prod (.buffer .nat) .nat)

def ticket (b : Buffer .nat) (n : Nat) : Value packet := some (b, n)

def inputs (b : Buffer .nat) (n : Nat) : Env [packet, .buffer .nat] :=
  Env.cons (τ := packet) (ticket b n)
    (Env.cons (τ := .buffer .nat) b Env.empty)

variable (b : Buffer .nat) (n w : Nat) (h old : Heap)

theorem accept (hv : b.Valid h) (hw : w ≠ 0) (hl : b.length < 2 ^ w)
    (hn : n < 2 ^ w) :
    (inputs b n).Rooted h ∧ EnvFits w (inputs b n) := by
  constructor <;> arena_launch
  all_goals trace_state

theorem lateWord (hw : w ≠ 0) (hl : b.length < 2 ^ w)
    (later : Unit → n < 2 ^ w) :
    ValueFits w (τ := packet) (ticket b n) := by
  arena_launch
  trace_state
  guard_target = n < 2 ^ w
  exact later ()

theorem lateRoot (hv : b.Valid old) (transfer : b.Rooted old → b.Rooted h) :
    ValueRooted h (τ := packet) (ticket b n) := by
  arena_launch
  trace_state
  guard_target =ₛ b.Rooted h
  exact transfer hv.rooted

theorem overflow : ¬ ValueFits w (τ := packet) (ticket b (2 ^ w)) := by
  simp [ticket, packet, ValueFits]

theorem absent (gone : ¬ b.Rooted h) :
    ¬ ValueRooted h (τ := packet) (ticket b n) := by
  simp [ticket, packet, ValueRooted, gone]

#print axioms accept
#print axioms lateWord
#print axioms lateRoot
#print axioms overflow
#print axioms absent
end TicketReview
```

## Checked replay

```lean
import Complexity.Computability.Ram.Compiler.Language.Arena.LaunchInputs
open Complexity.Language Ram.LanguageCompiler
namespace TicketReview

def packet : Ty := .option (.prod (.buffer .nat) .nat)

def ticket (b : Buffer .nat) (n : Nat) : Value packet := some (b, n)

def inputs (b : Buffer .nat) (n : Nat) : Env [packet, .buffer .nat] :=
  Env.cons (τ := packet) (ticket b n)
    (Env.cons (τ := .buffer .nat) b Env.empty)

variable (b : Buffer .nat) (n w : Nat) (h old : Heap)

theorem accept (hv : b.Valid h) (hw : w ≠ 0) (hl : b.length < 2 ^ w)
    (hn : n < 2 ^ w) :
    (inputs b n).Rooted h ∧ EnvFits w (inputs b n) := by
  constructor <;> arena_launch
  guard_target = 1 < 2 ^ w
  simpa using hw

theorem lateWord (hw : w ≠ 0) (hl : b.length < 2 ^ w)
    (later : Unit → n < 2 ^ w) :
    ValueFits w (τ := packet) (ticket b n) := by
  arena_launch
  · guard_target = 1 < 2 ^ w
    simpa using hw
  trace_state
  guard_target = ValueFits w (τ := .nat) (b, n).2
  change n < 2 ^ w
  guard_target = n < 2 ^ w
  exact later ()

theorem lateRoot (hv : b.Valid old) (transfer : b.Rooted old → b.Rooted h) :
    ValueRooted h (τ := packet) (ticket b n) := by
  arena_launch
  trace_state
  guard_target = ValueRooted h (τ := .buffer .nat) (b, n).1
  change b.Rooted h
  guard_target = b.Rooted h
  exact transfer hv.rooted

theorem overflow : ¬ ValueFits w (τ := packet) (ticket b (2 ^ w)) := by
  simp [ticket, packet, ValueFits]

theorem absent (gone : ¬ b.Rooted h) :
    ¬ ValueRooted h (τ := packet) (ticket b n) := by
  simp [ticket, packet, ValueRooted, gone]

theorem sameHeap (hv : b.Valid h) :
    ValueRooted h (τ := packet) (ticket b n) := by
  arena_launch

#print axioms sameHeap
#print axioms accept
#print axioms lateWord
#print axioms lateRoot
#print axioms overflow
#print axioms absent
end TicketReview
```

## Findings and reproduction

The baseline ran before syncing the frozen cache. The input is a present
optional ticket containing a natural-cell view and a number, followed by
the **same view** as a separate argument. No disjointness is needed for
these two input predicates. Neither predicate proves safe mutation.
All three blocks use the same regular definitions, theorem statements and
premises for the five original claims. The last block adds one positive
control. Each block is a separate stdin module.

| Claim | First replay | Checked replay |
| --- | --- | --- |
| `accept` | Rootedness closed. Only `1 < 2 ^ w` remained on the fit side. | Guarded that goal and used `simpa using hw`. |
| `lateWord` | The first guard expected the number bound and found the tag bound. A second goal was `ValueFits w (b, n).2`. | Discharged the tag as above. Checked the projected predicate and changed it to the number bound before applying the delayed evidence. |
| `lateRoot` | The strict guard expected `b.Rooted h` and found `ValueRooted h (b, n).1`. The derived fact was for `old`. | Checked the projection at **h** and used the explicit transfer. |
| `sameHeap` | Added after replay | Closed directly from validity. |

The second block deliberately reproduces a failing attempt. Its unsolved
goal and two guard errors are proof diagnostics. Ignore recovery-mode
axiom reports there. Strict syntactic guards also failed on some
identically printed terms during setup, including the baseline number
bound. The checked block uses ordinary guards on the printed predicates,
then `change` and guards on their mathematical forms. The traces show
the projections before conversion.

The delayed function and transfer let the proof finish after inspection.
Neither is a direct fact at tactic entry. The separate negation proofs
check semantic impossibility at the exclusive word limit and under an
explicit absence premise. A distinct heap variable alone implies no
absence. The transfer is a caller obligation, with no claim that all
heap changes preserve roots.

The joint positive proof goes from five body lines to three including
the diagnostic guard. The tactic removes both environment decompositions,
wrapper reductions and the manual validity projection. No private proof
adapter or shared helper was added. The two controls still require the
number bound or root transport, and both fit proofs use a one-line tag
conversion. The baseline already handled that conversion with simp.
A useful next check is whether simplifying the tag inequality and
displaying reduced leaf predicates improves diagnostics without broadening
search. This review covers component goals only. It makes no inference
about capacity, launch execution, termination or cost.

Baseline and checked replay exited 0. In both, `accept` and `lateRoot`
reported `[propext, Classical.choice, Quot.sound]`, as did the added
`sameHeap`. The other three reported only `[propext]`.

Run in WSL from the standalone library root with the assigned pre-cached
scratch. The baseline below requires the original scratch state for a
historical comparison. Repeating it after the sync checks compatibility
with the frozen cache. The ranges refer to this document.

```bash
set -eu
set -o pipefail
doc=docs/design/ProofWorkflow/R34-blind.md
dst="$HOME/complexity-loop-night/agents/r34-blind"
rsync -aR "$doc" "$dst/"
cd "$dst"
check_block() (
  export LEAN_NUM_THREADS=1
  export LEAN_PATH="$(lake env printenv LEAN_PATH)"
  sed -n "${1}p" "$doc" |
    flock "$HOME/.complexity-loop-build.lock" lean -j2 --stdin
)
check_block 6,54
rsync -a "$HOME/complexity-loop-night/driver34a/.lake/" .lake/
if check_block 60,107; then
  echo "First replay changed"
  exit 1
fi
# Compare all three diagnostics with the table above.
check_block 113,172
```

## Frozen B checked replay and separate contents check

```lean
import Complexity.Computability.Ram.Compiler.Language.Arena.LaunchInputs
open Complexity.Language Ram.LanguageCompiler
namespace TicketReview

def packet : Ty := .option (.prod (.buffer .nat) .nat)

def ticket (b : Buffer .nat) (n : Nat) : Value packet := some (b, n)

def inputs (b : Buffer .nat) (n : Nat) : Env [packet, .buffer .nat] :=
  Env.cons (τ := packet) (ticket b n)
    (Env.cons (τ := .buffer .nat) b Env.empty)

variable (b : Buffer .nat) (n w : Nat) (h old : Heap)

theorem accept (hv : b.Valid h) (hw : w ≠ 0) (hl : b.length < 2 ^ w)
    (hn : n < 2 ^ w) :
    (inputs b n).Rooted h ∧ EnvFits w (inputs b n) := by
  constructor <;> arena_launch

theorem lateWord (hw : w ≠ 0) (hl : b.length < 2 ^ w)
    (later : Unit → n < 2 ^ w) :
    ValueFits w (τ := packet) (ticket b n) := by
  arena_launch
  trace_state
  guard_target = ValueFits w (τ := .nat) (b, n).2
  change n < 2 ^ w
  guard_target = n < 2 ^ w
  exact later ()

theorem lateRoot (hv : b.Valid old) (transfer : b.Rooted old → b.Rooted h) :
    ValueRooted h (τ := packet) (ticket b n) := by
  arena_launch
  trace_state
  guard_target = ValueRooted h (τ := .buffer .nat) (b, n).1
  change b.Rooted h
  guard_target = b.Rooted h
  exact transfer hv.rooted

theorem overflow : ¬ ValueFits w (τ := packet) (ticket b (2 ^ w)) := by
  simp [ticket, packet, ValueFits]

theorem absent (gone : ¬ b.Rooted h) :
    ¬ ValueRooted h (τ := packet) (ticket b n) := by
  simp [ticket, packet, ValueRooted, gone]

theorem sameHeap (hv : b.Valid h) :
    ValueRooted h (τ := packet) (ticket b n) := by
  arena_launch

#print axioms sameHeap
#print axioms accept
#print axioms lateWord
#print axioms lateRoot
#print axioms overflow
#print axioms absent

theorem observed (xs : Array Nat) (obs : b.Contents h xs)
    (hw : w ≠ 0) (hs : xs.size < 2 ^ w) (hn : n < 2 ^ w) :
    (inputs b n).Rooted h ∧ EnvFits w (inputs b n) := by
  constructor <;> arena_launch
  trace_state
  guard_target = ValueFits w (τ := .buffer .nat) (b, n).1
  change b.length < 2 ^ w
  omega

theorem tooLong (xs : Array Nat) (obs : b.Contents h xs)
    (hs : 2 ^ w ≤ xs.size) :
    ¬ ValueFits w (τ := packet) (ticket b n) := by
  rw [obs.size_eq] at hs
  simp [ticket, packet, ValueFits, Nat.not_lt.mpr hs]

theorem noTag : ¬ ValueFits 0 (τ := packet) (ticket b n) := by
  simp [ticket, packet, ValueFits]

#print axioms observed
#print axioms tooLong
#print axioms noTag
end TicketReview
```

## Frozen A and first B comparison

The baseline and the first two replays above used the pre-sync cache
and frozen A respectively. The **first B** run used lines 60–107
unchanged after syncing driver34b. Count open goals immediately after
the tactic, before guards or manual closure.

| Original claim | First A | First B |
| --- | --- | --- |
| accept | 1 tag | 0 |
| lateWord | 1 tag and 1 numeric projection | 1 numeric projection |
| lateRoot | 1 buffer projection | 1 buffer projection |
| Total | 4 | 2 |

First B exited 1. The trace after `accept` was now unreachable (two
linter warnings). Both original guards still failed. The number guard
now saw `ValueFits w (b, n).2` first because the tag was closed from
the unchanged nonzero width. The strict root guard saw the same
`ValueRooted h (b, n).1` as A. These errors concern goal presentation.
The delayed evidence and heap transfer remain necessary. The original
two semantic negations passed independently.

For the checked B replay, only the two obsolete tag guard/proof pairs
were removed from the six checked A proofs. All other A guards, input
definitions and assumptions remain unchanged. Manual tag conversions
fell from two to zero. The positive body now has one line versus three
on A including its guard and five in the baseline. The original
`hl` is a direct handle bound. This comparison alone cannot measure
contents projection.

### Separate observation check on B

The additional `observed` theorem keeps the same ticket and aliased
environment. Its caller has actual contents and a bound on their size.
The first attempt ended at line 312 with exactly one open goal,
`ValueFits w (b, n).1`. The context already contained validity,
`xs.size = b.length` and rootedness. The standalone second binding
left no goal. Lines 313–316 record the diagnostic and completion.
There are zero manual projections of the size equality in this positive
proof and one manual conversion plus arithmetic step. No new adapter,
tag hint or direct handle bound was supplied. A next step is to expose
the projected buffer length to the same arithmetic reasoning before
leaving this leaf. No claim about the internal cause follows from
the trace.

The checked B block exited 0 with nine independent axiom reports.
The original six match A. `observed` uses
`[propext, Classical.choice, Quot.sound]`. The two extra negations
`tooLong` and `noTag` use only `[propext]`. The former explicitly
rewrites the size equality in its independent mathematical proof.
These establish rejection of an oversized observed view and zero-width
present tag, alongside the original overflow and absence controls.
No whole-launch, capacity or execution claim was added.

Continue the reproduction script above in the same scratch shell,
using the same locked helper. The two expected failures must exhibit
the diagnostics described above.

```bash
rsync -a "$HOME/complexity-loop-night/driver34b/.lake/" .lake/
if check_block 60,107; then exit 1; fi
if sed -n '253,312p;317,330p' "$doc" |
    flock "$HOME/.complexity-loop-build.lock" env LEAN_NUM_THREADS=1 \
      LEAN_PATH="$(lake env printenv LEAN_PATH)" lean -j2 --stdin
then
  exit 1
fi
check_block 253,330
```

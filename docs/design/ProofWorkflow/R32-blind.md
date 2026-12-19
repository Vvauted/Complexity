# R32 independent client

## Frozen design

A write returns the buffer index of the pointer cell (passed separately).
Read that cell and use its result as the final address. One borrowed buffer,
two different positions, no whole-array snapshot. Check both preservation
and forwarding on the reached heap. Fix one sibling level, unchanged cursor,
two leaf prices including initialization, and the scalar return. Controls
withhold cell inequality, word fit and a charge. Compare explicit transport
and the existing frame tactic before replay.

### Reproduction

The first Lean block is common. Append exactly one replay block, including
its namespace terminator. Use the A block with driver32a for the five-line
proof. Use the B block with driver32a to reproduce the failure and with
driver32b to check the three-line proof. For the pre-driver baseline, omit
the first import and append only `end Complexity.Language.BlindPointer`.
The original `Frozen.lean` stays read-only in the private scratch.

For example, from that scratch with this document synced at its relative
path, the following runs the B check. For A, change the cache name and
select block 2 instead of 3. Use a distinct output name for each run.

```sh
set -eu
rsync -a "$HOME/complexity-loop-night/driver32b/.lake/" .lake/
awk '/^```lean$/ { ++n; inside=1; next }
     /^```$/ { inside=0; next }
     inside && (n==1 || n==3)' docs/design/ProofWorkflow/R32-blind.md > CheckB.lean
export LEAN_NUM_THREADS=1 LEAN_PATH="$(lake env printenv LEAN_PATH)"
mkdir -p .lake/build/lib/lean
flock "$HOME/.complexity-loop-build.lock" lean -j2 -o .lake/build/lib/lean/CheckB.olean CheckB.lean
```

### Common program and baseline proofs

```lean
import Complexity.Computability.Ram.Compiler.Language.Arena.Measured.FramedCall
import Complexity.Language.Syntax
import Complexity.Language.Heap.Automation
import Complexity.Computability.Ram.Compiler.Language.FunctionBudget
import Complexity.Computability.Ram.Compiler.Language.Arena.Measured.FixedContract
import Complexity.Computability.Ram.Compiler.Language.Arena.Measured.Resume

namespace Complexity.Language.BlindPointer
open Ram.LanguageCompiler

source_program Chase where
  def put (xs : Buffer Nat) (i : Nat) (v : Nat) (j : Nat) : Nat := do
    xs.set i v
    return j

  def load (xs : Buffer Nat) (k : Nat) : Nat := do
    let y ← xs.get k
    return y

  def follow (xs : Buffer Nat) (i : Nat) (v : Nat) (j : Nat) : Nat := do
    let k ← put xs i v j
    let p ← load xs k
    let y ← load xs p
    return y

private def storePrice := function_cost% Chase.program Chase.putId
private def loadPrice := function_cost% Chase.program Chase.loadId

private theorem putTotal :
    Chase.put_contract (fun xs i v _ h => ∃ t, h.write xs i v = .ok t)
      (fun xs i v j h k t => k = j ∧ h.write xs i v = .ok t) := by
  ram_source_total_intro (xs i v j)
  rintro h ⟨t, wr⟩
  apply (TotalWP.seq_iff _ _).mpr
  exact TotalWP.write wr ((TotalWP.ret_iff _).mpr ⟨rfl, wr⟩)

private theorem putReady (w : Nat) :
    FunctionRealizable Chase.program w 0 Chase.putId
      (Chase.put_onArgs (fun xs i v j h => xs.length < 2^w ∧ i < 2^w ∧
        v < 2^w ∧ j < 2^w ∧ ∃ t, h.write xs i v = .ok t)) := by
  ram_source_realize (xs i v j)
  all_goals
    rcases ‹xs.length < 2^w ∧ _› with ⟨a,b,c,d,t,wr⟩
    first | assumption | exact ⟨t, wr⟩

private theorem loadTotal (x : Nat) :
    FunctionTotal Chase.program Chase.loadId
      (fun args h => h.read args.head args.tail.head = .ok x)
      (fun _ h y t => y = x ∧ t = h) := by
  ram_source_total_intro (xs k)
  intro h rd
  exact TotalWP.read rd ((TotalWP.ret_iff _).mpr ⟨rfl, rfl⟩)

private theorem loadReady (w x : Nat) :
    FunctionRealizable Chase.program w 0 Chase.loadId
      (fun args h => args.head.length < 2^w ∧ args.tail.head < 2^w ∧
        x < 2^w ∧ h.read args.head args.tail.head = .ok x) := by
  ram_source_realize (xs k)
  all_goals
    rcases ‹xs.length < 2^w ∧ _› with ⟨a,b,c,rd⟩
    first | assumption | exact ⟨x, rd, c⟩

private abbrev store (w : Nat) :=
  FixedContract.mk (putReady w) putTotal storePrice.property
private abbrev fetch (w x : Nat) :=
  FixedContract.mk (loadReady w x) (loadTotal x) loadPrice.property

private def S := callCost Chase.program Chase.putId storePrice.val
private def L := callCost Chase.program Chase.loadId loadPrice.val

variable {w limit cursor i j v : Nat} {h : Heap} {xs : Buffer .nat}
  (can : ∃ t, h.write xs i v = .ok t) (ptr : h.read xs j = .ok i)
  (apart : i ≠ j) (len : xs.length < 2^w) (fi : i < 2^w)
  (fj : j < 2^w) (fv : v < 2^w)

include can ptr apart len fi fj fv in
private theorem manual :
    ArenaReturns Chase.program w limit 1 Chase.followBody
      ⟨Chase.follow_args xs i v j, h⟩ cursor cursor (S + (L + (L + 4))) := by
  arena_invoke_fixed contract (store w)
  arena_resume as k t post range
  obtain ⟨eq, wr⟩ := post
  subst k
  have miss : t.read xs j = .ok i :=
    (Heap.read_write_of_ne_cell (buffer := xs) (other := xs) (index := i)
      (otherIndex := j) wr rfl (by omega)).trans ptr
  arena_invoke_fixed contract (fetch w i)
  arena_resume as p u readPtr fitPtr
  have hit : t.read xs i = .ok v := Heap.read_write wr
  arena_invoke_fixed contract (fetch w v)
  arena_resume

include can ptr apart len fi fj fv in
private theorem previous :
    ArenaReturns Chase.program w limit 1 Chase.followBody
      ⟨Chase.follow_args xs i v j, h⟩ cursor cursor (S + (L + (L + 4))) := by
  fail_if_success
    change ArenaReturns Chase.program w limit 1 Chase.followBody
      ⟨Chase.follow_args xs i v j, h⟩ cursor cursor (S + (L + 4))
  have checked : v < 2^w := by
    fail_if_success solve | clear fv; omega
    exact fv
  clear checked
  arena_invoke_fixed contract (store w)
  arena_resume as k t post range
  obtain ⟨eq, wr⟩ := post
  subst k
  arena_invoke_fixed contract (fetch w i)
  · fail_if_success solve | clear apart; heap_frame
    heap_frame
  · heap_frame
  arena_resume as p u readPtr fitPtr
  arena_invoke_fixed contract (fetch w v)
  · heap_frame
  · heap_frame
  arena_resume

include can ptr apart len fi fj fv in
private theorem best :
    ArenaReturns Chase.program w limit 1 Chase.followBody
      ⟨Chase.follow_args xs i v j, h⟩ cursor cursor (S + (L + (L + 4))) := by
  arena_invoke_fixed contract (store w)
  arena_resume as k t post range
  obtain ⟨eq, wr⟩ := post
  subst k
  arena_invoke_fixed contract (fetch w i) <;> try heap_frame
  arena_resume as p u readPtr fitPtr
  arena_invoke_fixed contract (fetch w v) <;> try heap_frame
  arena_resume

include can ptr apart len fi fj fv in
private theorem controls :
    ArenaReturns Chase.program w limit 1 Chase.followBody
      ⟨Chase.follow_args xs i v j, h⟩ cursor cursor (S + (L + (L + 4))) := by
  fail_if_success
    change ArenaReturns Chase.program w limit 1 Chase.followBody
      ⟨Chase.follow_args xs i v j, h⟩ cursor cursor (S + (L + 4))
  have word : Unit → v < 2^w := fun _ => fv
  clear fv
  arena_invoke_fixed contract (store w)
  · change v < 2^w
    fail_if_success solve | clear word; omega
    exact word ()
  · change v < 2^w
    exact word ()
  have fv := word ()
  arena_resume as k t post range
  obtain ⟨eq, wr⟩ := post
  subst k
  have sep : Unit → i ≠ j := fun _ => apart
  clear apart
  arena_invoke_fixed contract (fetch w i)
  · change t.read xs j = .ok i
    fail_if_success solve | clear sep; heap_frame
    have apart := sep ()
    heap_frame
  · change t.read xs j = .ok i
    have apart := sep ()
    heap_frame
  arena_resume as p u readPtr fitPtr
  arena_invoke_fixed contract (fetch w v) <;> try heap_frame
  arena_resume

#print axioms manual
#print axioms previous
#print axioms best
#print axioms controls
```

## A replay

The original first A attempt retained the two store steps and passed.
The five-line proof and its controls below are unchanged.

**A failure without those steps.** Before switching caches, I checked
the entire B block below with the common block on A as `AWithoutSteps.lean`.
The third call failed with `arena_invoke_fixed expects a measured return`.
In the controls, both `change` commands expected `t.read xs j = .ok i`
but found `t.read xs k = .ok i`. Two goals for `t.read xs i = .ok v`
also remained. The context still contained
`post : k = j ∧ h.write xs i v = .ok t`. This failed run is excluded from
the successful axiom audits.

```lean
include can ptr apart len fi fj fv in
private theorem replay :
    ArenaReturns Chase.program w limit 1 Chase.followBody
      ⟨Chase.follow_args xs i v j, h⟩ cursor cursor (S + (L + (L + 4))) := by
  arena_call contract (store w) as k t post range
  obtain ⟨eq, wr⟩ := post
  subst k
  arena_call contract (fetch w i) as p u readPtr fitPtr
  arena_call contract (fetch w v)

include can ptr apart len fi fj fv in
private theorem replayControls :
    ArenaReturns Chase.program w limit 1 Chase.followBody
      ⟨Chase.follow_args xs i v j, h⟩ cursor cursor (S + (L + (L + 4))) := by
  fail_if_success
    change ArenaReturns Chase.program w limit 1 Chase.followBody
      ⟨Chase.follow_args xs i v j, h⟩ cursor cursor (S + (L + 4))
  have word : Unit → v < 2^w := fun _ => fv
  clear fv
  arena_call contract (store w) as k t post range
  · change v < 2^w
    fail_if_success solve | clear word; omega
    exact word ()
  · change v < 2^w
    exact word ()
  have fv := word ()
  obtain ⟨eq, wr⟩ := post
  subst k
  have sep : Unit → i ≠ j := fun _ => apart
  clear apart
  arena_call contract (fetch w i) as p u readPtr fitPtr
  · change t.read xs j = .ok i
    fail_if_success solve | clear sep; heap_frame
    have apart := sep ()
    heap_frame
  · change t.read xs j = .ok i
    have apart := sep ()
    heap_frame
  arena_call contract (fetch w v)

#print axioms replay
#print axioms replayControls
end Complexity.Language.BlindPointer
```

## B replay

**First B attempt passed.** After syncing driver32b's cache, `cmp`
confirmed that `ReplayB.lean` and `AWithoutSteps.lean` were byte-identical.
Only the theorem names and their audit references differ from A's successful
script besides deleting `obtain ⟨eq, wr⟩ := post` and `subst k` in each proof.
The positive proof needed three calls and no other tactics. The controls
still needed both withheld word proofs and both pointer reads at `t`
after restoring separation. No retry or new helper was needed.

The six B audits below and in the common block reported only
`propext`, `Classical.choice` and `Quot.sound`. The old standalone
`arena_resume` scripts still passed unchanged on B. This client tests
reducible conjunctions exposed by the composed call, with no evidence
about opaque contracts or new frame rules.

```lean
include can ptr apart len fi fj fv in
private theorem replayB :
    ArenaReturns Chase.program w limit 1 Chase.followBody
      ⟨Chase.follow_args xs i v j, h⟩ cursor cursor (S + (L + (L + 4))) := by
  arena_call contract (store w) as k t post range
  arena_call contract (fetch w i) as p u readPtr fitPtr
  arena_call contract (fetch w v)

include can ptr apart len fi fj fv in
private theorem replayBControls :
    ArenaReturns Chase.program w limit 1 Chase.followBody
      ⟨Chase.follow_args xs i v j, h⟩ cursor cursor (S + (L + (L + 4))) := by
  fail_if_success
    change ArenaReturns Chase.program w limit 1 Chase.followBody
      ⟨Chase.follow_args xs i v j, h⟩ cursor cursor (S + (L + 4))
  have word : Unit → v < 2^w := fun _ => fv
  clear fv
  arena_call contract (store w) as k t post range
  · change v < 2^w
    fail_if_success solve | clear word; omega
    exact word ()
  · change v < 2^w
    exact word ()
  have fv := word ()
  have sep : Unit → i ≠ j := fun _ => apart
  clear apart
  arena_call contract (fetch w i) as p u readPtr fitPtr
  · change t.read xs j = .ok i
    fail_if_success solve | clear sep; heap_frame
    have apart := sep ()
    heap_frame
  · change t.read xs j = .ok i
    have apart := sep ()
    heap_frame
  arena_call contract (fetch w v)

#print axioms replayB
#print axioms replayBControls
end Complexity.Language.BlindPointer
```

## Engineering log

Independent post-freeze author. The planning reference is 25% heap and
frames, 25% fact reuse, 20% call composition, 15% control flow, 10% bounds
and 5% diagnostics. This check concentrates on the first three because
one write feeds two distinct read obligations through data-dependent calls.
These are priorities, not measured labor shares.

### Before replay

Only public library interfaces were used. The first Lean attempt omitted
the loaded word bound from the realization witness and used
`arena_return_step` before a direct fixed call, losing the expected
measured-return goal. The next attempt left generated argument projections
in the offset comparison and the uneliminated index `k` in the read.
Explicit view and index arguments fixed the manual comparison.
The generated `Chase.put_onArgs` observation still required extracting
the equality and write and substituting `k`. Both load observations
already substituted automatically. Manual and per-goal framing then passed.
When withholding `fv`, handling just one fit goal failed because a second
remained. The final control accounts for both. No change to program,
assumptions, depth, cursor or price.

The four baseline proofs passed before the first driver cache sync.

### A audit and comparison with B

The original A check covered `replay`, `replayControls` and all four
baseline proofs. No driver inspection or driver change. All checks
used direct WSL Lean with `-j2`,
`LEAN_NUM_THREADS=1`, the pinned Lake environment and the shared build
lock. Every printed theorem in the successful checks reported precisely
`propext`, `Classical.choice` and `Quot.sound`.

Nonblank body lines exclude signatures and controls. The per-goal proof
counts the positive commands only, omitting the price and fit probes and
the failed separation probe.

| Proof | Lines | Explicit frame work | Separate resumes |
| --- | ---: | --- | ---: |
| manual | 12 | two named facts, one offset inequality and one hit | 3 |
| previous | 12 | four individual heap_frame applications | 3 |
| best | 8 | two inline try heap_frame passes | 3 |
| A replay | 5 | none | 0 |
| B replay | 3 | none | 0 |

The first four retain the same two lines to expose the store observation and
substitute the index. Each load needs the same read for feasibility and
totality. Manual facts are reused by assumption. The prior batch tactic
already solves all four goals. A removes two explicit searches and three
resumes from the best script. B also removes the store projection and
substitution, with the same read and write evidence.

Shared private setup costs 38 nonblank lines from `storePrice` through
`L` inclusive. It includes two compiler prices, two source totality
proofs, two realization proofs, two fixed contract packages and two
call-charge definitions. No extra private proof supports the replay.
The author still chooses snapshots at the granularity of single reads,
supplies write success, pointer contents, distinct indices and four
word bounds, selects the contracts and expected values, and assembles
the sibling charge. Source totality has no budget premise.

With the word fact hidden, two fit goals precede the continuation work.
With separation hidden, two reads on `t` remain. Supplying the withheld
facts closes them. Dropping a load fails the definitional price check,
which establishes no lower bound. The successful claim is a measured
body return bound with real write and read effects. It does not publish
an output specification, a machine launch or an asymptotic bound.
Only local fixed contracts were exercised. A next check could compare
the same kind of reducible wrapper with a genuinely opaque observation
requiring an explicit elimination rule.

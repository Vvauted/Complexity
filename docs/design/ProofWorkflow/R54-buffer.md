# R54. Realizing a borrowed buffer update

## Scope and design

The buffer proof author tested the two existing realization statements in
isolated WSL scratch. The coordinator owns the optional strict pass.
The program, positive width, nonempty array, original input domains and
`using (clamp_realizable hw), clamp_total` were retained. The helper
returns the minimum and preserves its input heap. Its source totality is
independent of any cost or safety proof.

## Residuals

These are the case and target lines printed by Lean immediately after
`ram_source_realize`, with no hand-derived Boolean range, arithmetic
cleanup or heap substitution. The first two are from `clamp_realizable`.
The remainder are from `clipHead_realizable`.

```text
case body.right.isTrue
⊢ x < 2 ^ w
case body.right.isFalse
⊢ limit < 2 ^ w
case body.left
⊢ xs.length < 2 ^ w
case body.right.bufferFits
⊢ xs.length < 2 ^ w
case body.right.indexFits
⊢ 0 < 2 ^ w
case body.right.loaded
⊢ ∃ value, heap✝.read xs 0 = Except.ok value ∧ value < 2 ^ w
case body.right.body.arguments
⊢ value✝ < 2 ^ w ∧ limit < 2 ^ w
case body.right.body.nesting
⊢ 0 + 1 ≤ 1
case body.right.body.hfeasible
⊢ value✝ < 2 ^ w ∧ limit < 2 ^ w
case body.right.body.body.bufferFits
⊢ xs.length < 2 ^ w
case body.right.body.body.indexFits
⊢ 0 < 2 ^ w
case body.right.body.body.written
⊢ ∃ heap, finalHeap✝.write xs 0 value✝ = Except.ok heap
case body.right.body.body.post.left
⊢ xs.length < 2 ^ w
case body.right.body.body.post.right.bufferFits
⊢ xs.length < 2 ^ w
case body.right.body.body.post.right.offsetFits
⊢ 0 < 2 ^ w
case body.right.body.body.post.right.lengthFits
⊢ xs.length < 2 ^ w
case body.right.body.body.post.right.bound
⊢ 0 + xs.length ≤ xs.length
case body.right.body.body.post.right.body.left
⊢ xs.length < 2 ^ w
case body.right.body.body.post.right.body.right
⊢ xs.length < 2 ^ w
```

Both `ram_call_input` and `omega` independently close every target
above except `loaded` and `written`. In particular, the two copies of
the helper input use the fresh read's own range. No Boolean encoding
target survives in this helper. `PrimFits` for `.le` checks the two
operands, already available in the input conjunction. Removing the
local `booleanFits` causes an unused `hw` warning. The public width
premise stays in place. This example cannot validate a general rule
that encodes a Boolean at positive width.

## Evidence at the accesses

The direct combination of `ram_call_input`, `buffer_access` and
`omega` failed on both existential targets. Each also resisted
`solve | ram_arguments`. The read context contains

```text
nonempty : 0 < contents.size
a✝ : xs.Contents heap✝ contents ∧ xs.length < 2 ^ w ∧ contents[0] < 2 ^ w ∧ limit < 2 ^ w
```

Exposing the components makes plain `buffer_access` succeed. Even after
that projection `ram_call_input` alone does not supply the witness.
The write context additionally contains

```text
value✝¹ : ℕ
a✝³ : heap✝.read xs 0 = Except.ok value✝¹
a✝² : value✝¹ < 2 ^ w
value✝ : Value Ty.nat
finalHeap✝ : Heap
a✝¹ : value✝ = min value✝¹ limit ∧ finalHeap✝ = heap✝
a✝ : value✝ < 2 ^ w
```

Splitting the original input alone still leaves the write open.
`buffer_access using loaded` with the actual read named, or
`buffer_access using ‹Heap.read _ xs 0 = .ok _›` in this context,
uses the right conjunct of the postcondition directly. No heap rewrite,
new semantic lemma or private proof adapter is necessary. A strict leaf
pass can project conjunctions locally and try matching read equations
with rollback. The explicit selection works here because the relevant
read is unambiguous. Multiple reads may require trying another candidate.
An unchanged handle does not establish current contents.

The following complete cleanup after the original `clipHead` realization
step also passed in scratch with the existing public tools. It needs only
the contents and head range from the input for the read.

```lean
  all_goals
    first
    | ram_call_input
    | buffer_access using ‹Heap.read _ xs 0 = .ok _›
    | obtain ⟨observed, _, headFits, _⟩ := ‹xs.Contents _ contents ∧ _ ∧ _ ∧ _›
      buffer_access
```

## Negative controls and checks

A first negative control split `‹…›` and cleared the projected head
range. That still let `buffer_access` succeed because the original packed
premise remained. Destructing the named original premise instead made
the missing-head-range and missing-contents checks fail as intended.
Generalizing the target heap or view alone also blocked the read.

For the write, selecting the same read failed when the postcondition
was cleared, and again when only its heap equality was removed while
retaining the minimum equation. Generalizing the target's returned heap,
view or index separately also blocked closure. Each control was paired
with success on the unchanged goal. A preliminary tactic diagnostic
with recovery enabled gave misleading success flags. The conclusions
here use direct theorem proofs and explicit `fail_if_success` checks.

The scratch module used the pinned public imports and the exclusive
slot 2 lock with `LEAN_NUM_THREADS=1` and `lean -j2 BufferCompiled.lean`.
Successful checks printed `[propext, Quot.sound]` for `clamp_realizable`
and `[propext, Classical.choice, Quot.sound]` for `clipHead_realizable`.
The author still supplies the contents, index validity and necessary
ranges. The published runner derives the head range from represented
memory. No assumption about disjointness or post-call heap identity
was added.

## Public migration and validation

After clearance, the example imports `RealizationSafety` in place of
`BufferAccess`. Only the cleanup in `clipHead_realizable` changed.
The unchanged structural step is followed by `all_goals ram_source_safe`.
No local hints, manual decomposition, heap substitution or private helper
remain. The existing `clamp_realizable` proof stays as written. Its
remaining inequalities were already trivial, and removing its width
derivation left the named width premise unused in scratch.

On the real `loaded` leaf the strict tactic failed without the original
contents or head range, and after changing just the target heap or view.
On `written` it failed for a different returned heap, a fresh index and
after deleting the heap equality but keeping the minimum equation.
The direct tactic closed both unchanged leaves.

Separate scratch controls supplied reads of cells 1 and 0 on the same
heap before a helper postcondition `v = min x limit ∧ finish = h`.
Writes at `finish` succeeded at either cell. Clearing the matching
read while keeping the other blocked each write. A different returned
heap still failed. For late observations, the following context sufficed
for both `ram_source_safe` and a direct call to `Tactic.closeBranchGuard`.

```text
actual : h.read xs i.succ = .ok v
seen : h.read xs (i + 1) = .ok n
fits : n < 2 ^ w
⊢ v < 2 ^ w
```

Clearing either read or the range blocked the safety tactic. With actual
reads of cells 0 and 1 yielding `v` and `u`, contents `a` and
`a[0] < 2 ^ w`, supplying `observed.read second` then
`observed.read first` via `using` closed `v < 2 ^ w`. The reverse
order closed `u ≤ a[1]`. Supplying only the other cell failed in each
case. Removing the range blocked the first conclusion. These checks use
definitionally matching reads and an explicit heap equality. They do
not establish transport through arbitrary writes or infer a new range.

Early probes warned about unused distractors. The final controls use
each candidate in a positive case. They and the complete migrated
`Examples/Language/BufferCompiled.lean` passed without warnings in
sequential isolated slot 2 WSL checks. Scratch `#print axioms` reported
`[propext, Quot.sound]` for `clamp_realizable` and
`[propext, Classical.choice, Quot.sound]` for `clipHead_realizable`,
`clamp_costBound`, `clipHead_costBound` and `clipHead_runUntil_le`.
No statement, width, capacity, source specification or price changed.

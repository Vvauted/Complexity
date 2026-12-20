# R43 independent launch review

## Scope and prior art

The independent scratch program reads a Boolean mask, reads a natural
buffer on the true branch and otherwise returns an optional natural.
The launch passes `some (incoming j)`. The proof goal concerns the argument
tuple, not safety of the read on either branch.

* `FunctionLaunch.mk` needs capacity, `EnvFits` and the exact `HeapRep`.
  `Encoding.ValueFits` charges each buffer length, the scalar index and the
  optional tag and payload. The descriptor address has no validity premise
  here. This makes a launch a poor substitute for source totality.
* `ram_arguments` already exposes the five ranges, tries direct evidence,
  uses width positivity for the tag and attempts linear arithmetic. Its
  `using` form projects an existing environment. It does not reconstruct
  the current representation.
* `HeapRep.view_length_lt` combines `view_extent_le` with stack capacity.
  `Buffer.Contents.valid` and `size_eq` provide the missing bridges.
  `arena_launch` has a different remit including object roots and shape
  extensions. Transferring that root search to fixed placement is unnecessary.

## Adversarial checks

Use the same width and limit for two distinct heap representations. A
validity proof at the earlier heap alone cannot feed the current memory's
view lemma. A bound already derived from the earlier representation and
that validity proof is about a natural number. It remains usable with a
new entry and heap. This says nothing about validity or contents there.
An independent numerical proof for every field should suffice even with
no validity observations. Test rejection with full goal closure, since a
tactic leaving a range goal has not established the launch.

## Before and after

The same generated four-argument tuple, launch statement, capacity, memory,
mask contents, natural view validity, legal-index family, payload-fit family
and request bound were used on both sides. There is no client-side helper.
Two ordinary variants compiled in seven proof lines each. The arithmetic
variant is below. The other lets `ram_arguments` expose the remaining
individual goals and gives each proof explicitly.

```lean
  refine ⟨capacity, ?_, memory⟩
  have ml := memory.view_length_lt seen.valid capacity
  have := memory.view_length_lt valid capacity
  have := capacity.positive
  have := (legal j hj).trans_eq seen.size_eq
  have := fits j hj
  ram_arguments
```

```lean
  ram_launch capacity, memory using [legal j hj, fits j hj]
```

This saves six proof lines, or 12 to 6 lines counting the unchanged
five-line theorem header. Both use the same shared declarations. The new
import subsumes ArgumentTactic and Heap.ViewRange. Two facts still have to
be specialized by the caller. The tactic supplies the constructor, width
positivity, two length bounds, validity projection, model-size equality
and argument decomposition. Linear arithmetic was already available.
The work is shared in launchFields, viewFacts, ranges and launch, including
the context scan and cleanup. These are implementation and elaboration
costs, with no claim of reduced proof term size or execution time.

## Validation

After the R42 build lock cleared, the independent baseline and both shorter
variants passed. The first dependency check preceded publication. Against
the public Valid/Contents version, the mixed tuple passed with both facts.
Without the optional payload fit, full closure failed and the remaining
goal was exactly `incoming j < 2 ^ w`. A manual proof resumed it. A sibling
goal survived. A non-proof in `using`, the wrong memory and a stale validity
proof without a derived bound all failed to close. Explicit earlier length
evidence worked. A projected current validity fact worked amid two
representations. Purely numerical inputs with no observations worked.
The first scratch run warned about unused decoys in rollback checks.

## Final read checks and recommendations

The first attempt to use successful reads against the base public module
left both lengths, the index and the payload open. Its failed elaborations
were discarded. After publication of `readRanges`, the same two observations
on the current heap closed the launch with `ram_launch capacity, memory`.
The manual comparison used seven proof lines including the constructor,
`Heap.read_eq_ok_iff.mp` for the mask, two length bounds (one via
`Buffer.valid_of_read`), positivity, the `memory.read` payload projection and
`ram_arguments`. Both versions kept the two read equations as inputs. The
private shared `readRanges` helper still proves these consequences for a
successful read. No client helper was necessary.

A natural read supplied via `using [load trivial]` worked with a valid mask.
Leaving out that specialization failed. With a current mask read and valid
natural view, supplying only an old heap's read did not discharge the
payload. Providing the numerical inequality from `(prior.read num).2.2`
then worked. A different entry at the same heap and a different depth
also failed the direct launch checks. The final locked `lean -j2` run
passed without warnings against public imports. All twelve final scratch
`#print axioms` checks reported only `propext`, `Classical.choice` and
`Quot.sound`. The initial ordinary variants had the same axiom set.

Keep heap matching local and allow callers to supply portable bounds.
Keep the residual-goal behavior. When testing rejection, use
`fail_if_success solve | ram_launch capacity, memory` to distinguish an
open range from a closed proof. The tactic inspects direct observations
and forward read equations. For nested evidence pass the projection
explicitly. Neither a loaded word nor a successful launch proves the word
is a legal index into another buffer. Source safety, postconditions and
execution costs remain independent. No blocking issue found in these cases.

## Projection revision

Rechecked the transfer author's Windows `LaunchViews.lean` through locked
Lean stdin with the published `lengthFacts` revision. The nonzero-offset
case passed directly with `writable : j < n`, without `change`. All twelve
prior scratch cases passed again. Two new cases used literal Boolean views
with nonzero offsets and an independent index below the literal length.
Both validity and successful read evidence worked. Reading index zero
did not justify an unrelated index when its own bound was removed.

One limitation remains for `some (incoming j)`. Given only
`incoming j < n` for a natural view of length `n`, the launch left
`incoming j < 2 ^ w` open. Ordinary `ram_arguments` did the same even
with an explicit `n < 2 ^ w`. The control with a variable descriptor
also left the payload open. The exact fit premise worked, and a third
new case retained the weaker premise and closed the residual goal with
`exact payload.trans (memory.view_length_lt xsOk.valid capacity)`.
Count this as one extra author step for that shape. Keep optional payload
arithmetic as a follow-up for argument decomposition. The final fifteen
scratch axiom scans reported only the same three standard axioms, with
no warnings or remaining goals.

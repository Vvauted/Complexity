# R61 measured reads after a call

## Application and proof boundary

Use the existing continuation in `MeasuredGuards.lean`. The callee
supplies a returned index, its word range, and a disjunction about
valid indices on the returned heap. Neither index is independently
known valid. The author still derives each chosen bound with the
guard fact from `arena_resume +guards` and provides `post.1.read h`.
The resumption already exposes the contents proof. The measured pass
can specialize the array range hypothesis to the observed cell and
use the view length bound. No local adapter or extra postcondition
was needed. The unchanged price equation checks the maximum of the
two branch charges, both jumps and the comparison by reflexivity.
The 16 steps exclude the callee and invocation overhead.

## Adversarial checks

The continuation cannot finish from the branch arithmetic without
a successful read. The isolated read and return use the same typed
operations at a fixed cursor. The positive price is `readCodeSize + 4`.
Complete attempts check that an arbitrary observation cannot choose a
width or index. After selecting both, remove the descriptor or payload
bound separately. Change only the target heap or index, or supply a
bound for a different value. In each case discard the connecting
equality in the negative attempt and restore the original target
for the positive proof. The shorter return charge of three also fails.

An initial scratch control generalized both the observation and goal
to the same heap, so its success was correct. Another draft tried to
clear premises while an open price depended on the context. The
unreachable-tactic warnings exposed the setup failure. The final checks
use target-only changes and a fixed read price. The standalone draft
also needed a correction to the indentation of the budget test.

## Open width finding

With the first public API, the following complete attempt unexpectedly
succeeded on the existential width and index goal.

```lean
apply Exists.intro
refine ⟨i, ?_⟩
arena_return_step +reads
```

The context included a successful read and both ranges at the particular
width `w`. The width of the goal was still open. The check exposed
unwanted inference of a witness, not a false execution theorem. The
other controls passed when this one check was omitted in scratch.
The coordinator's revised `observedRead` checks for open width,
statement or entry arguments before selecting an observation.

## Validation

Confirmed the successful public API build and compared both shared
`ReturnStep.lean` and `Tactic.lean` with the Windows sources. A temporary
mismatch stopped a probe before Lean ran. Rechecked equality after the
public rebuild. The complete manual page including the open width
control then passed without diagnostics in isolated WSL scratch under
the slot 1 lock with the pinned public path, `LEAN_NUM_THREADS=1` and
`lean -j2 -R docs docs/ComplexityDocs/Verification/MeasuredGuards.lean`.
Scratch-only `#print axioms ComplexityDocs.Verification.MeasuredGuards.readSmaller_bound`
reported `[propext, Classical.choice, Quot.sound]`. No change to the
existing statement, capacity or price was required.

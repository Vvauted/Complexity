# R111 Recursive calls on more than one loop round

## Design

[IterationInduction.lean](../../../Examples/Language/IterationInduction.lean)
uses the general [loop interface](R111.md). The client owns the
application and checks. The generic proofs live in
`Complexity.Language.Verification.LoopInduction`. No changes to the
declaration generator or source semantics are required by the client.

The [earlier control example](R108-control.md) returns in the first
true body. Here `Saturate.clip n cap` starts with index zero. At each
true guard it recursively calls `clip i cap`. A result equal to the cap
returns immediately. Otherwise the next index is the child result plus
one. A false guard falls through to the final return of the index. This
small recurrence makes the next head depend on the child value as well
as the child heap. It is designed to test proof reuse across
successive calls.

## Reuse and remaining work

The head invariant keeps the original arguments and heap and records
`i ≤ n` and `i ≤ cap`. On an active head the guard gives `i < n`.
The child hypothesis applied to the observed equation gives
`child = min i cap` and the heap equality. Thus the child result is
`i`. A normal body excludes the return branch, so `i ≠ cap` and the
updated head satisfies both bounds.

A single Lean `case'` block handles both generated cases. Inside it,
`run.loop_invariant reached (start n cap h) (by …)` infers the call
predicate from `reached` and the invariant from `start`. The author
writes the preservation proof once. Lean elaborates it in both
contexts. Each handler then unpacks the resulting `exit` at its own
control index.

* Normal completion exposes the last false guard. Together with the
  invariant this gives `i = n` and `n ≤ cap`.
* Early return exposes the final true guard and the body at the
  guard's actual output. That body's own child hypothesis gives the
  value and heap at this last call. The assignment cannot certify a
  return.

The generated theorem supplies the loop execution and `Along` in
each handler. The client no longer inverts the loop execution, builds
reachability proofs, or manually pairs a WP with call hypotheses.
There is no private trace, step adapter or second interpreter. The
inline proof avoids restating the motive through `atSlot` and
`clip_onArgs`. The author still identifies the state at a head,
names the generated handler arguments and follows primitive bindings
inside each supplied path. Both kinds of body completion require
applying `ih rfl call` and relating the result to the current index.

## Existence and controls

Successful induction assumes a finite invocation. To supply one,
`clip_eval` uses strong induction on the input and a separate
`TotalWP.while_variant` argument. Calls decrease from `n` to `i`.
Continuing rounds decrease `n - i`. The WP only needs a successful
return. The final result and heap follow from `clip_of_success`.
The termination argument still needs to establish that a continuing
round is legal and makes progress. There is no budget or width premise.

For an arbitrary heap, the checks use `clip 2 2` and `clip 3 2`. Both
take the normal steps from zero to one and from one to two. The first
then stops at a false guard. The second calls `clip 2 2` from its
third body and returns immediately. Both yield two on the original
heap. A separate proof shows that `clip 1 2` and `clip 2 2` have
different observations.

The four `fail_if_success` checks reject using the head as the body
entry before the guard equation, replacing the child index by its
successor, dropping the child's success premise, and treating a
returning path as a normal iteration. Matching positive substitutions
in a private probe accepted the actual after-guard state, the original
call index and the returning postcondition.

## Validation

The first probe exposed a parser constraint. The source declaration
uses `(n : Nat) (cap : Nat)` since the grouped binder was rejected.
Private WSL probes used two Lean threads under the slot 2 lock, first
with the loop proofs supplied inline and then through the built
`Complexity.Language.Verification.LoopInduction` import. The coordinator
reported a successful shared build of the common inline proof.
The final private check with the public import passed (exit 0),
including the simplified substitution of the child value and heap in
the return case. The generated principle, `clip_of_success`, `clip_eval`,
`Exec.loop_invariant` and both specialized exit theorems reported only
`propext`, `Classical.choice` and `Quot.sound`.

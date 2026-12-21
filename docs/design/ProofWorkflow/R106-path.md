# R106 source path evidence

All ten rules passed private Lean checks against the published
`Complexity.Language.Verification.CallInduction` in WSL.

## Interface for generation

Import `Complexity.Language.Verification.PathEvidence`. In
`Complexity.Language`, the plain definition
`PathEvidence pg P stmt normal returned entry` is the conjunction
`TotalWP pg stmt normal returned entry ∧ Along pg P stmt entry`.
The predicate P has the same dependent slot, arguments, initial heap,
value and final heap as `Along`.

All lemmas live in `PathEvidence`. Only `of_eval_at h along` has two
explicit arguments. It produces the body evidence at the given arguments
and heap, with false normal postcondition and return postcondition
`fun value finish => value = v ∧ finish.heap = f`.
Each other rule has just the explicit argument `h`.

* `letPrim`, `ret`, `skip`, `assign`, `write` and `read` give the forward
  direction of the matching `TotalWP` equivalence with `PathEvidence pg P`
  for the continuation. A write returns the new heap, equation and
  normal postcondition. A read returns the cell value, equation and
  scoped continuation.
* `seq` gives `PathEvidence pg P first (fun mid => PathEvidence pg P second normal returned mid) returned entry`.
* `branch` gives the true equation and yes evidence or the false equation
  and no evidence, each at the same entry.
* `call` gives the following nested existentials and conjunctions.

```lean
∃ value heap, pg.eval fn (args.eval entry.locals) entry.heap = Part.some (.ok value, heap) ∧
  P fn (args.eval entry.locals) entry.heap value heap ∧
  PathEvidence pg P continuation (fun finish => normal finish.tail)
    (fun result finish => returned result finish.tail)
    (State.cons value ⟨entry.locals, heap⟩)
```

## Proof obligations

The definition lets the direct projections reuse the existing `TotalWP`
rules. For `seq`, the witness in `TotalWP.seq_iff` includes the execution
of the first statement. Only its normal case supplies the premise for
`Along` at the second statement. A return retains its own postcondition
and the fault case has a false postcondition.

For `read` and `call`, use the very equation obtained from the source
rule to obtain the continuation from `Along`. The caller keeps its
locals and receives the callee's final heap. A branch applies the
corresponding implication to the test equation at the current entry.
No cost, termination measure or second execution is required. Clients
still supply a successful invocation and its `Along` proof.

## Private checks

The Windows module matched the source checked before the appended
probes. Slot 1 used the exclusive lock, `LEAN_NUM_THREADS=1` and
`lake env lean -j2` with the pinned imports and unchanged limits.
Both runs exited successfully.

* `Program.induct_eval_at` supplied the success and path hypotheses to
  `PathEvidence.of_eval_at success along` for a generic body step.
  At a call to the selected slot, `child rfl` gave the motive on the
  exact arguments, input heap, result and output heap.
* After a successful write, `PathEvidence.write (PathEvidence.seq h)`
  yielded the heap used in both the next call equation and its child
  hypothesis. A read followed by a call used the loaded value in the
  extended argument environment. A true test selected the call branch.
  An early return yielded the original return postcondition.
* Three `#check_failure` probes reported type mismatches. A bare
  `TotalWP` lacked the path evidence for `call`. Resuming on the old
  heap in `State.cons v entry` disagreed with the actual continuation
  state `State.cons v ⟨entry.locals, f⟩`. After an early return the
  postcondition could not supply evidence for the skipped call.

`#print axioms` on the ten rules and six positive applications reported
only `propext`, `Classical.choice` and `Quot.sound`. The client proofs
are private checks. The library adds only the conjunction and its
requested eliminations.

# R48. A trailing run on a borrowed buffer

## Consumer plan

The application owns the two proofs in `Examples/Language/WorkDepth.lean`.
The coordinator owns read matching and shared builds. Keep `Trailing.count`,
`run`, `input`, `core` and the public claims intact. Use the existing
`run.induct_unfolding` to expose the result and branch facts together.
Introduce the resource arguments after induction so the recursive
certificate still covers every admissible call. Use the same mathematical
index in both proofs and test the public paired pass with `seen.read hi`.

The key test is the miss. It has no recursive hypothesis, so an unknown
loaded value can leave an unaffordable recursive branch open. Check that
the pass can finish with the current successful read and cannot finish
with a read from a changed heap or a different cell. Keep those controls
in isolated scratch. This consumer exercises the paired pass. Independent
single-resource clients and the implementation belong to the other work
in [the round plan](R48.md).

## Decision and obligations

Adopted the result-indexed induction in both proofs. The generated cases
supply zero, hit with a recursive hypothesis, and miss without one.
The answer in each goal is already specialized. There is no second
decision on equality and no manual unfolding of the mathematical model.
The generated case names are less descriptive than the branch conditions.
The useful part here is that a miss cannot accidentally use a recursive
hypothesis and the hit contracts remain explicit.

The alignment makes a concrete difference. The resource pass now accepts
`have read := seen.read hi` at `i` for the source read at `i.succ - 1`.
The author no longer restates the read at the computed coordinate.
Evaluation uses `seen.read hi` directly in source simplification. There is
no private lemma, index conversion, application-specific tactic or extra
import. Each proof still obtains `hi` from its own prefix premise and
simplifies the optional lookup in the guard. Those steps are repeated
because the evaluation and resource contexts introduce their observations
at different points. The paired proof still unpacks the environment,
supplies `core` and `Nat.add_mul`, and establishes the recursive target,
contents and smaller prefix from the actual call state.

## Scratch controls

Used `fail_if_success (solve | ram_source_bounds ...)` on the actual
paired goals. In a hit the read alone failed to close the goal without
supplying the paired induction hypothesis. With that certificate the
recursive precondition still had to be proved. In a miss each of the
following attempts failed to finish.

- No successful read equation was supplied.
- `seen.write_exists` wrote `values[i] + key + 1` at the same cell.
  `Heap.read_write` supplied a successful read on the resulting heap.
  The proof established that this heap differs from the input heap
  and that the new value also misses the key.
- An existentially unpacked buffer supplied a read with the right value
  at the right index and heap, without a proof identifying the buffer.
- When `i + 1` was in bounds and also missed the key, the proof supplied
  `seen.read` there. Adding the correct read at `i` closed that branch
  with the neighboring read still present.

The ordinary miss closes without any recursive certificate. These are
tests of what the paired tactic can discharge. They do not establish a
general theorem about search completeness or authorize transport through
writes. The resource statement still concerns successful realizations.
Evaluation remains independent of budgets and machine execution.

## Validation and failures

Used `~/complexity-loop-night/agents/r48-decisions` with the shared public
`LEAN_PATH` from `lake env printenv LEAN_PATH` and `LEAN_NUM_THREADS=1`.
Each file was checked separately with
`flock "$HOME/.complexity-loop-second.lock" lean -j2 FILE.lean`.
The Windows source copied to `WorkDepth.lean` with scratch axiom queries
and the control variant `Decisions.lean` both passed without warnings.
In each check `#print axioms` reported no axioms for
`WorkDepth.run.induct_unfolding` and only `propext`, `Classical.choice`
and `Quot.sound` for `WorkDepth.count_eval` and `WorkDepth.bounds`.

In the changed-heap control, `omega` initially failed on the inferred
cell equality from `Except.ok.inj`. Giving that equality the explicit
type `values[i] = values[i] + key + 1` exposed the arithmetic. The
wrong-index check initially left its goal unchanged after the rejection,
triggering an unused-tactic warning. Closing that same case immediately
with the correct read also verified the positive control. No shared
sources or builds were changed in WSL.

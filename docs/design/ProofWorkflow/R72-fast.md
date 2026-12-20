# R72 local guard decisions on two read clients

## Final public view control

After `r72-users.log` reported `Build completed successfully (3591 jobs).`,
I checked the updated public `Examples/Language/ReadGuards.lean` in private
WSL slot 2. The new `fail_if_success (generalize xs = other; solve | ram_source_bounds)`
passed alongside the index and heap controls after the load-equation fix.
The module passed without warnings, tracing or profiling. Its scratch
source matched Windows byte for byte before the two appended queries.
`#print axioms ReadGuards.lookup_empty_bounds` and
`#print axioms ReadGuards.submit_rejected_bounds` each reported only
`propext`, `Classical.choice` and `Quot.sound`.

## Retry after instantiating assigned terms in load equations

`r72-guard-local.log` reported `Build completed successfully (898 jobs).`
The private slot 2 retry used the same imports and declaration-local
`trace.Complexity.sourceGuard` on positives only. Both files passed.
Every test was resolved locally in both work and depth. No fallback
or error was reported.

* `WorkDepth.bounds` gave true for empty length. On a hit the length
  test was false and the cell equality true. On a miss both were false.
* `ReadGuards.lookup_empty_bounds` gave true for `code = 0`.
* `ReadGuards.submit_rejected_bounds` gave false for `amount < limit`.

The retry omitted negative probes, axiom queries and profiling.

## Initial result before the load-equation fix

The public `r72-branch-users.log` ended with `Build completed successfully (1447 jobs).` before the checks. Both current modules passed, including the refusal checks. The local decision covers the length tests. Every positive test involving a loaded cell still used the general solver.

| Reached test | Required direction | Trace for work and depth |
| --- | --- | --- |
| `count` at zero, `len = 0` | true | local true in both |
| `count` on each nonempty branch, `i + 1 = 0` | false | local false in both |
| `count` on a hit, `value = key` | true | general solver in both |
| `count` on a miss, `value = key` | false | general solver in both |
| `lookup`, `code = 0` | true | general solver in both |
| `submit`, `amount < limit` | false | general solver in both |

The scan trace starts with two local true events, then alternates local false and general solver four times. There are no negative probes inside this proof. In the slot and request proofs the first scratch run included failure controls. Diagnostic marker tactics produced unused-tactic warnings and their messages were grouped separately from the guard traces. I therefore isolated the two positive declarations by removing only those markers and the `fail_if_success` lines in a second scratch copy. Its four general solver events and no local successes confirm that the positive cases themselves fall back.

## Shapes inferred from the rules

The trace class reports the decision path only. The following are the expected natural comparisons after coordinate simplification, with `v` denoting the fresh payload introduced by `read_of_success`.

* The scan needs `v = key` at `heap.read xs (i.succ - 1) = .ok v`. The author gives `heap.read xs i = .ok values[i]` and `values[i] = key` or its negation from the normalized optional lookup. The indices are definitionally equal.
* The slot needs `v = 0` at `heap.read xs (i + 1) = .ok v`. The premise reads zero at `nextSlot i`, definitionally `i.succ`.
* The request needs `v < limit` at `heap.read xs i = .ok v`. The premise reads `n` at the same coordinates and supplies `limit < n`, ruling out `n < limit`.

The common step is identifying the introduced payload with the observed one. A specific place to inspect is `SourceGuard.identifyLoads`, which tests `decl.type.consumeMData` and skips `type.hasMVar` before comparing two reads. The general solver's `alignReads` first instantiates assigned metavariables. Check that the generated read survives this filter and that the normalized proposition contains its payload before considering broader comparison rules. The trace does not establish the failing internal step.

## Refusals and verification

The original missing slot read blocked closure. On the request, removing the reverse comparison, removing the read, changing the index or changing the heap each blocked closure. The added scratch control `fail_if_success (generalize xs = other; solve | ram_source_bounds)` also blocked charging only the skipped branch for another view. These tests retained work `20 + 2` and internal depth zero without a helper certificate.

The current Windows modules were copied into private WSL `agents/r72-fast` with their imports intact. I scoped `set_option trace.Complexity.sourceGuard true in` to the three resource declarations, using the pinned public path and exclusive slot 2 lock, one Lean process at a time. No profiler or limit changes. `#print axioms` for `WorkDepth.bounds`, `ReadGuards.lookup_empty_bounds` and `ReadGuards.submit_rejected_bounds` reported only `propext`, `Classical.choice` and `Quot.sound`. No public Lean edits.

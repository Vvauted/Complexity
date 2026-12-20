# R51 traversal consumer

## Scope and plan

Use the existing traversal and its sequential caller. The author already
has the buffer observation and size-indexed work. Reconstructing loop
progress to obtain simultaneous stack capacity would duplicate work.
Infer the helper, traversal and pair depths in that order. Restrict
the uniform traversal depth to the work domain. Test a guard call and a
direct return independently. Leave semantic rules, tactics, registration
and shared builds to their owners.

The reference split is 25% heap and frames, 25% proof reuse, 20% calls,
15% control flow, 10% resource bounds and 5% diagnostics and documentation.
This task concentrates on reuse and calls because the existing frame is
already available and the missing premise for composition is depth.

## Author obligations

The author supplies the immediate callee certificate at each call edge
and the initial array for `boundedMap_costBound`. No hidden adapter,
generated local coordinates, per-round invariant or instruction arithmetic
is needed here. The domain remains `args.head.Contents heap contents`
and the work remains `boundedMapBodyBound contents.size`. Capacity counts
internal calls only. Successful realizations are required. These bounds
do not establish existence, a minimum depth or a physical stack limit.

## Validation and failures

Ran one WSL Lean job at a time in `agents/r51-users` with the shared
exclusive lock, public pinned `LEAN_PATH`, `LEAN_NUM_THREADS=1` and
`lean -j2`. The unmodified copy of `Examples/Language/TraversalDepth.lean`
passed. Its three `rfl` checks give 0 for the helper, 1 for the traversal
and 2 for the sequential pair. A scratch copy with the independent guard
control and `#print axioms` passed. Each of `incrementDepth`,
`boundedMapDepth`, `boundedMapPairDepth` and `boundedMap_workDepth`
reported only `propext`, `Classical.choice` and `Quot.sound`.

The independent scratch program uses `active n` returning `0 < n`.
Starting with `i := n`, it loops while `active i`, returns directly at
`i == 1`, otherwise decrements and returns zero on normal exit.
The only call is in the guard. With local bindings for the two certificates,
`firstDepth.val = 1` holds by `rfl`. This checks the opposite placement
of the call from the traversal. It does not prove reachability.

Before the inline fix, in a single equality example, passing
`(function_depth% Scan.program Scan.activeId).property` inline to
`function_depth% Scan.program Scan.firstId` failed to unify the selected
call with the guard depth metavariable. The successful scratch adaptation
was to use `let activeDepth := function_depth% Scan.program Scan.activeId`,
then bind the caller with `using activeDepth.property` and project its
proof. The public traversal already names each certificate. No private
proof or change to the source program was required.

The scratch negative file produced all five intended failures.

- Omitting the helper left the actual `Stmt.call Implementation.incrementId`
  depth obligation open inside the traversal.
- Supplying `incrementDepth.property` to the pair failed because the call
  expected a bound on `Implementation.boundedMapId`.
- Using `(boundedMap_workDepth contents).depth` as a uniform certificate
  for the pair left two `Contents` goals, one at entry and one at the
  actual intermediate heap. The successful uniform certificate has a
  separate proof over all inputs.
- Trying to reuse the traversal proof at capacity zero and the pair proof
  at capacity one through `mono_bound` failed on `1 ≤ 0` and `2 ≤ 1`.
  These failures test the direction of the capacity rule.

## Inline proof isolation before the fix

Repeated the same equality in scratch with independent term-level
`let` bindings. Here `H` abbreviates `function_depth% Scan.program Scan.activeId`
and `C p` abbreviates `function_depth% Scan.program Scan.firstId using p`.
These abbreviations describe syntax only. Each row ends in `.val = 1 := rfl`.
For the non-loop comparison use `QuotientWindow.Ops.program`, `hoursId`
and `hourId` in those positions.

| Term before projection | Scan.first | Ops.hour |
| --- | --- | --- |
| `(let helper := H; let caller := C helper.property; caller)` | pass | pass |
| `(let helper := H; C helper.property)` | pass | pass |
| `(let caller := C (H).property; caller)` | fail | pass |
| `(C (H).property)` | fail | pass |
| `(let cert := (H).property; C cert)` | pass | pass |

Both failures begin with `Tactic 'apply' failed: could not unify the conclusion of the term`
in `h.body.head.tests`. The selected function is already `Scan.activeId`.
The conclusion carries a maximum containing a projected subtype with
unresolved fields `⟨?m.98, ?m.99⟩` in the local caller case. The target has
`state✝` and `?h.body.head.guardDepth`. The later `rfl` type mismatch is
secondary. These checks isolate the embedded proof at the guard call.
They do not determine the underlying elaborator mechanism.

A scratch expansion of the caller passed with `let cert := (H).property`
before `ram_source_depth_intro`, after `intro _ _`, or immediately before
`ram_source_depth_step +loops using cert` in the first branch of
`apply StmtDepthBound.mono`. A hygienic quoted macro for this caller
taking `proof:term:max` also passed with the original inline proof argument.
Its first branch was

```lean
· let cert := $proof
  ram_source_depth_step +loops using cert
```

This supports pre-binding a single proof before structural descent.
A list of heterogeneous certificates would need separate bindings,
preserving candidate selection. That case was outside this check.
All checks reused the original scratch and exclusive lock.

## Public r51-inline retest

Both WSL scratch checks passed against the rebuilt public modules with the
same exclusive lock. The two formerly failing rows now pass unchanged.
With the helper proof inline, both the local caller and the inline caller
reduce to depth 1 by `rfl`. Neither needs a user binding for the helper.

A second countdown uses a `Nat → Bool` guard helper and a `Nat → Nat`
predecessor helper in the continuing body, with a direct return at one.
Supplying both inline projections in a single `using [⋯]` list inferred
depth 1 by `rfl` in both orders. Each call therefore encountered the other
function first in one of the checks. This exercises closed certificates.
Polymorphic fallback was outside this retest.

For `Scan.first`, after `ram_source_depth_intro`, introductions and
`apply StmtDepthBound.mono`, both bare `ram_source_depth_step` and the
ordinary step with the inline helper left the same goal. The scratch
`trace_state` showed `StmtDepthBound Scan.program` on
`Scan.first_loop1.Guard.while Scan.first_loop1.Body` at the initialized
state with `?h.body.firstBound`. In each proof the next step
`ram_source_depth_step +loops using (function_depth% Scan.program Scan.activeId).property`
discharged that loop. Both function claims required `0 < args.head`.
The ordinary step with a helper was tested with constant capacity 1.
The bare step was tested with capacity `args.head`, where the remaining
comparison used the positive input premise directly.

## Handoff

R52 can instantiate `boundedMap_workDepth` twice. Use
`boundedMap_total_frame` on the left and separation to carry the right
observation to the reached heap. To retain both outputs and the outside
frame, use the right frame as well, or reuse `boundedMapPair_total` for
the complete source result. Keep both work charges and reuse capacity.
Preserve word ranges, code and stack capacity, placement and launch
premises for actual execution. The pair work composition remains separate.

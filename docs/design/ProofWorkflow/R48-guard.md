# R48 independent read guard

## Design and ownership

The coordinator owns the resource tactics and shared builds. This client checks
reuse of a source observation across work and depth, with a conditional helper
call as the observable consequence. This fits the 25/25/20/15/10/5 priorities
for arrays, reuse, calls, control flow, bounds and diagnostics.

In [ReadGuards](../../../Examples/Language/ReadGuards.lean), a slot immediately
after a header contains either zero or a payload code. Zero returns immediately.
The other arm calls `decode`. No decoder certificate is supplied. Success requires
selecting the zero arm. The source theorem proves that evaluation actually
returns zero at the original heap independently of any resource premise.

## Original public diagnostic

Before publication, after exposing the input with `change`, the paired pass saw
both `heap.read xs (nextSlot i) = .ok 0` and
`heap.read xs (i + 1) = .ok value`. It needed `value = 0` to prove
`decide (value = 0) = true`. The two indices agree by reduction.
`ram_source_bounds` instead left `noCost` and `noDepth` on
`Stmt.call decodeId ...`, an unresolved maximum in the work comparison
and `max 0 ?depth ≤ 0`. Giving the work comparison slack did not supply
the missing call proof. Explicitly changing the observation to the computed
index closed both passes, including at the tighter body charge of 20.

An initial `simp only [Env.tail_cons, Env.head_cons]` made no progress on
the packaged input. The cost-only step also failed to unify a literal budget
with a sum containing an unknown continuation. Applying `StmtCostBound.mono`
before the step and using `ram_bound` afterwards fixed that independent issue.
The first failed elaboration reported `sorryAx` for its failed declaration.
Only successful reruns count below.

## Validation and controls

Ran `lean -j2 ReadGuards.lean` in isolated WSL scratch with
`LEAN_NUM_THREADS=1`, the public Lake environment and the exclusive
`.complexity-loop-second.lock`. The updated public path accepted all three
proofs using the original mathematical index. The cost path used the monotonicity
step above with `ram_source_cost_step`. Depth used `ram_source_depth_step`
directly. The paired path used `ram_source_bounds`. The body costs 4 for the
addition, 5 for the read, 4 for equality and 7 for the selected return and
branch. Initialization adds 2. Internal call depth is zero.

For each path, scratch used existential elimination to hide the identity of
a heap, buffer and index witnessed by the original successful read. After
clearing the original read, each of the following contexts failed to close
under `fail_if_success` with `solve`.

| Only evidence retained | Cost | Depth | Paired |
| --- | --- | --- | --- |
| No read | rejected | rejected | rejected |
| Same slot and buffer on an arbitrary heap | rejected | rejected | rejected |
| Same heap and slot on an arbitrary buffer | rejected | rejected | rejected |
| Same heap and buffer at an arbitrary index | rejected | rejected | rejected |

The witnesses add no theorem premises. Clearing all auxiliary facts and keeping
the original observation closed each positive control. The final scratch run
used a sequential cost proof after an earlier tactic grouping produced
unreachable-tactic warnings. The public example retains the missing-read
control. The other controls stay in scratch.

Scratch `#print axioms` reported only `propext`, `Classical.choice` and
`Quot.sound` for `ReadGuards.empty_cost`, `ReadGuards.empty_depth` and
`ReadGuards.empty_bounds`. A fresh copy of the Windows module passed with
the same result for `ReadGuards.lookup_empty` and
`ReadGuards.lookup_empty_bounds`. An optional replay of a shorter
`i.succ` variant with the frozen directory first failed at import because
that directory shadowed `Complexity.Language.Syntax`. The named index used
here has the direct pre-publication diagnostic above.

## Remaining work

The author supplies the successful read. The paired proof exposes the input
predicate with `change` but keeps `nextSlot i`. The source evaluation still
changes the index to `i + 1` for simplification. There is no private adapter.
Different heaps require a frame or fresh observation. The nonempty case needs
its own decoder proof. These conditional statement resources do not discharge
word width, launch, capacity or physical footprint obligations.

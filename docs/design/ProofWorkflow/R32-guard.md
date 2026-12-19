# R32 boundary client

## Freeze before elaboration

Use a one-slot table parameterized by a fixed contract. Clear a singleton
Boolean buffer known to contain true, yielding unit, false and a view frame.
Require that snapshot for totality, realizability and pricing. Call twice
with distinct arguments x then y, given y.Disjoint x (same object allowed).
Return literal 9. Require both length ranges, 9 < 2^w, child depth d ≤ k,
caller depth k+1, arbitrary limit and unchanged cursor. Both calls have
the same certified function bound b. Check callCost p 0 b + (callCost p 0 b + 4)
exactly as an envelope. Reject its predecessor by comparison, not by
claiming optimality. Check missing separation, false heap identity, width
and depth independently. Compare manual projection with heap_frame after
arena_resume. No concrete leaf implementation or minimal-price claim.

Boundary author owns the independent guide and controls. Coordinator owns
driver design. Planning weights 25/25/20/15/10/5 for frame, reuse, calls,
control, bounds and diagnostics. Focus here on their intersection.

## Measured baseline

The first elaboration failed to infer OfNat for Fin slots.length.
Use the explicit zero slot with a decidable bound. An attempted
`refine ArenaReturns.mono ?_ ?_` left the implicit bound unknown.
Direct application to the fixed expression works. Field notation
`post.2.contents` exposed a function, so manual uses the qualified theorem.
The controls initially used syntactic guard equality (identical rendering,
different terms), tried a local fact on a pending input (frame tactic
reported an unexpected goal and the sibling goals lacked that fact), and
expected depth before the continuation. Use definitional guards, check
frame failure in isolation, discharge each input separately and check
depth after the continuation in the old proof.

Both old proofs and all controls passed direct Lean before installing
driver32a. The byte-compared read-only copy is
`~/complexity-loop-night/agents/r32-guard/FramedCalls.baseline.lean`.
The guide retains both old positive proofs. Private setup consists of
slots, slot and clearBoth. No adapter, local solver or leaf proof.
The caller requires the full FixedContract as a hypothesis.

| Positive proof | Invocation and resume lines | Extra transport lines | Explicit transport work |
| --- | ---: | ---: | --- |
| manual | 4 | 1 | Name mid and snapshot goal, project post.2, reverse sep, supply hy |
| previous | 4 | 1 | Name mid and snapshot goal, run heap_frame once |
| framed | 2 | 0 | None, optional observation names retained |

The old named fact served three predicates already. The new command
removes the intermediate assertion and composes commands. This experiment
shows no stronger separation reasoning or reduction in proof search time.

## Frozen replay

After copying the frozen cache, replaced only the call sequences and
removed the intermediate assertion. First run had one error at line 93,
`arena_invoke_fixed expects a measured return` on the second call in
residual. The old order was literal, depth, depth. Discharging each depth
immediately after its call, then the literal, passed without driver edits.
The positive and missing-separation proofs needed no adjustment.

With supply cleared, heap_frame fails on the actual middle snapshot.
The same search succeeds in previous with sep. Three obligations remain
on mid with separation delayed, each filled by the explicit frame rule.
Snapshot uniqueness proves mid ≠ h. The Unit arguments delay evidence
for checks, without strengthening the required inputs. The measured
bound accepts the precise nested sum. shortPrice refutes the weakening
comparison to a return charge of three. A cheaper execution is not ruled out.

Authors still provide the leaf evidence, initial observations, separation,
word ranges and stack room. The pair uses no allocation and tests only
the fixed form. Next check a caller with distinct pricing and feasibility
predicates and one overlapping view protected by a single-cell effect.

## Verification

Private WSL scratch, pinned Lake environment, LEAN_NUM_THREADS=1,
shared second lock, direct lean -j2 with an olean output. Separate
locked stdin audit of manual, previous, framed, needsSeparation, residual
and shortPrice reported only propext, Classical.choice and Quot.sound
for each. No aggregate build. Codex authored the client and checks.

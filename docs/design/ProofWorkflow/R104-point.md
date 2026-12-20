# A range update at its actual launch

## Interface and evidence

In [Execution](../../../Examples/Language/SegmentBeats/Execution.lean),
`Visit.executeAt` already has the launch and one mathematical visit
`run : Visit t B ql qr cap p lo hi h s f n d`. The same witness gives
two independent facts.

* [Visit.eval](../../../Examples/Language/SegmentBeats/Machine/Source.lean)
  identifies the successful evaluation of `Beats.chmin` on the four
  views and the actual arguments starting at `h`. Its returned sum is
  `s` and its final heap is `f`. The existing `chmin_total run` converts
  that equation via `exactCall` and `FunctionTotal.of_eval_at`.
* `run.measured` bounds the core by `toll * n` at depth `d + 1`, with
  the cursor restored. The launch allows `height + 1` levels. The
  author still proves `d ≤ height` and `B ≤ 2^w`. The physical launch
  supplies the word ranges, view lengths, placement and capacity.
  Initialization adds two instructions before the outer call charge.
  The final halt adds one. Address coverage of this same outcome
  follows from `out.heapAccesses_below`.

Use `ram_execute launch using run.measured, run.eval as out post same paid`
and retain the existing construction of the result. The pointwise
conversion is still useful elsewhere. Only this one invocation should
stop requiring the caller to name it.

## Private preparation

The private candidate changes only that tactic invocation. Negative
drafts use another initial heap, another cap, a fault equation, a
different function and missing depth or width evidence. A separate
bisection client extracts an exact evaluation from `peak_total a` and
uses it alongside the existing measured body.

## First result on the public driver

The complete private module passed on the first invocation. I compared
the candidate with the current Windows module after the R102 commit.
The published edit replaces only `chmin_total run` with `run.eval` inside
`Visit.executeAt`. In particular the measured induction, result tuple,
width and depth evidence, access bound and all statements are unchanged.
Both the widened launch and the exact-depth `Visit.execute` specialization
passed. `#print axioms` on both reported only `propext`,
`Classical.choice` and `Quot.sound`. After publication clearance I
verified that the Windows file still matched the pre-edit source,
applied the single replacement, then compared the complete result
with the checked candidate. They match, including the R102 induction.

## Pointwise controls

Six unguarded private attempts checked where the driver stops.

* A second visit with the same arguments and result but another initial
  heap left `h = old` in the source precondition.
* A visit on the same heap with another cap left equality of the
  actual `chmin_args` and the environment containing `otherCap`.
  The same result and final heap do not identify the invocation.
* A `.error` equation required a total specification or successful
  evaluation with its heap. The equation for `Beats.routeId` failed
  at source specification matching against `Beats.chminId`.
* Omitting `depth` left `d + 1 ≤ height + 1`. Omitting `width` left
  `B ≤ 2 ^ w` as a measurement premise. No failure used a limit.

In a separate private client I used `FunctionTotal.iff_eval` on
`peak_total a`, passed the resulting equation to `ram_execute` with
`Peak.measured`, and transported the saved `IsPeak` and unchanged heap
to the measured outcome via its exact postcondition. This recovered
the original interval maximum, cursor and invocation price. The
separate proof reported the same three standard axioms.

Checks used isolated WSL slot 1 with the shared exclusive lock, pinned
public dependencies, `LEAN_NUM_THREADS=1`, `lean -j2` and unchanged
settings. No private conversion lemma or launch assumption was added.

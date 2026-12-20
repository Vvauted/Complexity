# R44 independent review of physical frames

## Scope and controls

The 25/25/20/15/10/5 planning reference prioritizes frames and reuse here.
This review isolates the public tactic on arbitrary sets of absolute cells.
There are no concrete writes, view layouts, algorithm definitions or tree
lemmas. I planned the controls from the design and public interface before
inspecting tactic behavior.

For heaps a, b, c and d, the useful path runs from a through b to c.
An additional edge from d to c competes at the destination. In the
disconnected control, b leads back to a instead of c. Renaming the set
cannot connect d to this cycle. A reverse inclusion cannot authorize
narrowing. Negative checks attempt a complete proof inside
`fail_if_success` and return an existing edge independently.

## Frozen baseline

The assigned public baseline is 7146672. The isolated WSL directory is
`~/complexity-loop-night/agents/r44-review`. Each run uses the shared
Lake environment, one exclusive `~/.complexity-loop-build.lock`,
`LEAN_NUM_THREADS=1` and `lean -j2`. The initial inputs are
`Signature.lean` and `Baseline.lean`, with adjacent `.lean.log` files.
No local modules or private proof helpers supply facts to the probes.

Both commands exited 0. The signature check confirmed that `mono`
requires the old set to be contained in the new one and `trans` shares
both the set and middle heap. All eight baseline declarations printed
only `propext` and `Quot.sound` under `#print axioms`. Five unused-variable
warnings concern the cycle, decoys and negative-only evidence.

| Probe | Checked baseline |
| --- | --- |
| unchanged | Two same-set edges close by `heap_frame`. |
| rejected | Reverse containment, disconnected cycle and renamed disconnected cycle all fail to close. |
| widened | Search fails. The direct proof is `(ab.mono inc).trans bc`. The sibling is discharged separately. |
| forwardEq, reverseEq | Search fails in both orientations. Transport by `eq ▸ ab` or `eq.symm ▸ ab` works. |
| rawUnion | Search fails. Supply `ab.mono Set.subset_union_right`. |
| supplied | Even `using [ok 0 rfl]` fails. Supply `ab.mono (ok 0 rfl)`. |
| residual | With the inclusion still packaged, strict search fails. After `try heap_frame_steps` the entire frame remains. Use the same manual term. |

The packaged fact requires explicit application and is absent from
the disconnected controls. The residual observation alone cannot
distinguish a thrown error from a tactic returning an unchanged goal.
The explicit terms above are the complete manual adaptations.

An unwrapped follow-up resolves the ambiguity. `StepsBefore.lean`
failed when an inclusion was offered to the remaining frame. An
unreachable-tactic warning also invalidated its extra cycle probe because
a section variable occurred only inside the attempted proof. I bound
that heap explicitly in `ControlsBefore.lean`. This rerun exited 0.
`guard_target` confirmed the full frame after `heap_frame_steps`, with
an unused-tactic warning. A same-set decoy in either order did allow
complete search. A cycle of three region equalities and two heap cycles
did not supply a path from an unrelated start. All four declarations
printed only `propext` and `Quot.sound`.

## Published candidate

I used the normal pinned public path after the 15:38 CST publication.
`Checked.lean` (17 declarations) and `StrictChecked.lean` (8) exited
0. All 25 `#print axioms` reports list only `propext` and `Quot.sound`.
Unused assumptions are decoys or negative controls. An unreachable
final tactic in the minimal negative check follows a failed target guard.
The standalone `Minimal.lean` below independently confirms that target.

* The old same-set path and all strict rejection checks still work,
  including missing links with valid inclusion and a wrong-direction
  inclusion through an alias. There was no unconditional frame proof.
* The chain with a competing final edge, both equality directions and
  the right operand of a raw union now take one `heap_frame` each.
  A packaged inclusion takes `heap_frame using [ok 0 rfl]`. The author
  supplies the application. No local helper proves containment or
  performs transport. All four orders and support variants of the
  competing edge close with this hint and fail strictly without it.
* With no decoy, steps expose one inclusion on a single edge and both
  inclusions on two differently supported edges. The latter use the
  two projections of the author's conjunction. Both strict and partial
  search preserve the separate sibling after `constructor`.
* `After.lean` failed a target guard on a genuinely missing link.
  Given a to b and d to c, backward search leaves a to d. I had
  expected b to d. The checked proof supplies
  `(ab.mono inc).trans (bridge 0 rfl)` for that prefix. No bridge
  is fabricated. The theorem and hypotheses are unchanged.
* `Strict.lean` failed on raw `inner ∩ spare ⊆ inner`. Giving
  `using [show inner ∩ spare ⊆ inner from Set.inter_subset_left]`
  suffices. General set reasoning remains an author obligation.
  Lean's recovery output for the failed declarations in these two
  drafts included `sorryAx`. Only successful reruns count above.

## Initial diagnostic failure, resolved in the follow-up

`Minimal.lean` deliberately stops at the observed unsolved goal.
Write F for `Heap.PreservesOutside` here. In order, give
`F inner a b` and `F outer d b`, with containment available only
after applying a supplied function. Ask for `F outer a b`.
`heap_frame_steps` leaves `F outer a d`. Clearing the second edge
exposes exactly `inner ⊆ outer` and the application completes the proof.

`Decoys.lean` preserves a two-edge reproduction. With a to b to c
on inner, putting d to c last selects the unrelated edge and demands
a to d. A decoy on spare also demands `spare ⊆ outer`. Putting the
decoy first leaves two copies of `inner ⊆ outer`, one per real edge.
The attempt to solve only those inclusions failed in the two decoy-last
cases. This is an order-sensitive diagnostic issue. Strict search
with evidence succeeded in every order.

Keep full proof search first. In partial search prefer a branch whose
new goals are only containment obligations. Defer branches leaving
a physical prefix until connected alternatives have failed. Restrict
this check to new goals and preserve siblings. A local workaround is
to clear the decoy or provide the inclusion explicitly. No library
changes were made in this review.

## Connected-path preference

The follow-up public build resolves both reproductions. The coordinator
will move `Complexity.Language.Examples.PhysicalFrames.connectedPath`
unchanged into [PhysicalFrames](../../../Examples/Language/PhysicalFrames.lean)
and remove the standalone `FramePaths.lean` file.
The real edges use small then large supports. A later large edge ends
at the same heap from an unrelated start. Strict search fails while
containment is packaged in a conjunction. Steps leave exactly
`small ⊆ large`, followed by the original `large.Nonempty` sibling.
Two target guards check this order. The only manual work is projecting
the supplied pair. There are no private helpers or explicit frame terms.

After the publication signal I used the same pinned path and lock.
All four scratch runs exited 0. Across 33 `#print axioms` outputs,
each listed only `propext` and `Quot.sound`.

* `Published.lean` checked a copy of the standalone module with the axiom
  query appended. It produced no warnings. This run predates integration
  and does not cover the combined module.
* `Paths.lean` replayed the four decoy variants. Both orders now
  expose the two real inclusions even with a third support. A cyclic
  detour at the finish leaves only the one required inclusion on a
  mixed path. Cyclic aliases still cannot supply an absent start.
* `Reversed.lean` reversed all three edge declarations in the new
  regression, reran strict controls and checked the minimal case
  without clearing the decoy. The expected inclusion survives.
* `Rechecked.lean` reran the 17 main probes unchanged. A genuinely
  missing prefix still requires a real connection. Authors still
  establish containment, and identical inclusions may appear twice.

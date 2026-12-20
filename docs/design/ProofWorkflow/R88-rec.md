# R88 recursive consumers

Read-only review of public Windows sources. No Lean run, build or lock.

## What a helper family can recover

* In SegmentBeats `Machine/Source.lean`, `route_total` is a clean fit.
  Match `args = Beats.route_args lo hi ql qr cap x a ∧ k = h` against
  the reached environment and heap. The last two operands come from
  the two successful reads. This removes the router argument list in
  `cutBudget` and `splitBudget`. Its postcondition still needs the
  caller's action equation to select the path.
* The two `lower_total` calls use different indices and heaps. Their
  inputs expose only `mx, cnt, sm, p, cap` and the current heap. They
  omit `t.snd`, the bound `B` and the resulting sum and heap. Keep
  `pushL` and `pushR` as explicit evidence. Likewise `pull_total`
  can match the two returned sums but needs `join`. Neither visit counts
  nor output heaps can be inferred from `chmin_args`. The measured
  `Machine/Layer.lean` already shares witnesses via `arena_call … given`.
  `Visit.paired` now projects `Visit.measured` directly.
* Splay's `splay_execute` in `Compiled.lean` and `splay_execute_within`
  in `Sequence.lean` specialize `splay_total` and `splay_workDepth_at`
  with the same key function, query and tree. Match the query from the
  actual arguments and the key function and tree from `Input.represented`
  at the current heap and three views. A root alone cannot determine
  either. Recheck `Input` for totality and the weaker `splayCostPre`
  separately. These callers use `execute_covered_within`, so extending
  call-list selection alone will not change them. `SplayWorkDepth.lean`
  already selects local recursive bounds and uniform rotations.

## Next independent direction

Probe composition of preservation proofs across recursive sibling updates.
In SegmentBeats `Bridge.lean`, `Rep.children` transports each sibling
across the other push. `Rep.visit` repeats this across both recursive
returns and threads `ol, or', fl, fr` twice to recover the parent row
and the outside frame. Start with ordinary lemmas composing `Other` and
`OutsideTree` at matching intermediate heaps, then apply `Rep.frame`
using `siblings`. Preserve the distinction between row preservation and
physical cell equality.

Check Splay's `CorrectnessLeft.lean` and `CorrectnessRight.lean`. Both
repackage the recursive representation, inorder equality and frame as
`BufferTree.Change` before reconnecting the parent. Reuse existing
`Change.trans`, `replace_left/right` and `rebuild_left/right`. Require
the actual write for replacement and root equality for reuse. Reject a
stale heap, missing separation or missing uniqueness. Keep the search,
rotation and progress arguments explicit. Add a shared interface only
if it removes repeated transport in both clients without equally large
private adapters.

## Router preparation on r87-selection

In a private copy of `Machine/CutBudget.lean`, the original exact domain
and `Visit.cut` premises checked with the added `LocalCalls` import and

```lean
+local using [route_total lo hi ql qr cap x a h, update.eval,
  lowerBudget.property, routeBudget.property]
```

The successful lower equation carries the actual result and final heap.
The author still supplies `update` and the action equation. A private
comparison instantiated the original ordered budget at the same arbitrary
input. Both work and depth equalities closed by `rfl`. The public depth
claim remains one. The ordered controls remain in the copy. The tag-only
control now checks full closure with `solve` alone and the complete list
needs no trailing `all_goals`. These were the only linter cleanups.

The exclusive slot 2 check passed without warnings on the pinned WSL
imports with `LEAN_NUM_THREADS=1`, `lean -j2` and unchanged limits.
`#check cutBudget` confirmed the original domain. `#print axioms` for
`cutBudget` and `cutBudget_depth` reported only `propext`,
`Classical.choice` and `Quot.sound`. Separate negative runs gave
`h = f` for a router specialized at the update's final heap, no source
contract for `Beats.lowerId` when omitting `update.eval`, and
`⊢ heap✝ = h` for the ordered tag-only case. No timeout was involved.

The next check replaces only the router specialization with the bare
family after the R88 build. No public Lean edit was made.

## Published cut on r88-selection

The first private probe passed with
`+local using [route_total, update.eval, lowerBudget.property, routeBudget.property]`.
The reached call determines all seven router arguments and its heap.
The author still supplies the action equation and the successful update
at that heap. The old ordered and new inferred work and depth fields
each agreed by `rfl` for arbitrary inputs with the original premises.
`#check cutBudget` confirmed the exact argument and heap domain.
`#print axioms` on `cutBudget` and `cutBudget_depth` each returned only
`propext`, `Classical.choice` and `Quot.sound`.

Separate private declarations exposed the failures without wrappers.
Without the cut equation the local chain left work and depth goals
at lower calls. Omitting `update.eval` gave no source contract for
`Beats.lowerId`. Specializing the router at the wrong heap required
`h = f`. In ordered mode, removing the cut equation or the returned
tag blocked test selection. Removing the heap identity left
`heap✝ = h`. Omitting lower left both statement bounds at that call.
Repeating the router failed to unify `Beats.routeId` with `Beats.lowerId`.
No refusal involved a timeout.

The full positive file and controls passed without warnings in exclusive
WSL slot 2 under the original settings. The Windows module matched the
checked source after removing the private comparison and inspection
commands. Only the import, helper selection and two linter cleanups
changed in Lean. The measured route and launch obligations are intact.

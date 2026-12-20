# R101 Local charge for a recursive range update

**Direct induction verified.** All three cases now use
`case budget => ram_bound [toll]`. The coefficient is computed from
`Beats.chminId` with the three helper measurements. Neither `toll`
nor `Visit.measured` references `layer` or `layer_le`. The
`Machine.Layer` import still provides the `Run` abbreviation and the
definition used by the compatibility theorem.

## Compatibility and diagnostics

`by dsimp only [toll, layer]` alone proved
`toll = (layer 0 0).val` in private scratch. No arithmetic, propositional
rewrites or extra limits were needed. The named proof depended only on
`propext`, `Classical.choice` and `Quot.sound`.

The first production check passed directly, including the original
`layer_le` proof. Skip and cut used `ram_bound [toll]`, split used
`ram_bound [toll, Nat.mul_add]`. A second whole-file check showed the
explicit distributive law was redundant. The only failure was at
the additional private `example : toll = (layer 0 0).val := rfl` with
`maximum recursion depth has been reached`. A second probe with
`unfold toll layer` then `rfl` reached the same limit. The restricted
definitional simplification above projects the old subtype directly.

## Design

Keep `Visit.measured` on its original visit, with the actual heap, word
width, cursor, depth `d + 1` and bound `toll * n`. Change the source of
`toll` to the typed body of `Beats.chminId`. The table supplies the
existing uniform measurements for `routeId`, `lowerId` and `pullId`.
The split calls the same lower helper twice. Both recursive calls
retain their initialization and invocation charges. Only the recursive
body contributions are zero in the proposed local coefficient.

The public induction uses exactly the R98 pairs and the same
unfolding of `middle`. On skip and cut the desired comparison is the
observed path against `toll * 1`. On split it is the actual six calls
against `toll * (nl + nr + 1)`. In particular the two calls to
`Beats.chminId` must pay body charges `toll * nl` and `toll * nr` on
the actual successive heaps. The first arithmetic probe used
`ram_bound` with the coefficient and the distributive law exposed.
`callCost_eq_add` already separates a body charge from the compiler's
fixed call overhead. No new estimates or changes of limits are needed
to state the goal.

## Remaining author work

The author specifies the three helper slots and their existing body
measurements, the branch-specific lists of source and measurement
pairs, `using [fit]`, and `unfold middle at left right ihL ihR`.
The author still supplies the recurrence `toll * n` and the induction
over the given visit. The automatic comparison without
the named coefficient left `budget` in each case. Supplying only
`toll` let the existing solver expose call charges and handle the
products. No explicit multiplication rewrites, child price assignments,
manual charge comparison, private compatibility lemma or extra helper
was used in the public proof.

## Private raw refusals

* Omitting `(Beats.pullId, pullPrice.property)` failed at term elaboration
  with `no helper measurement for Beats.pullId in Beats.program`. Pairing
  the same slot with `lowerPrice.property` gave
  `the measurement is for another program or body`. Listing the root
  as a helper gave `the recursive body is accounted for separately`.
* Removing the right child pair but retaining the complete allowance
  stopped at `Beats.chminId` on `h₃`. The left source had different
  arguments or heap. The coefficient supplied no missing execution.
* Retaining both pairs and omitting only the right child from the
  allowance left the two actual
  `callCost Beats.program Beats.chminId` terms with arguments
  `toll * nl + 2` and `toll * nr + 2` against `toll * (nl + 1)`.
  The comparison stayed open after trying `ram_bound [toll]`.
* For skip, keep all three reads, the route call including initialization,
  the comparison and the return. Pricing the observed true branch at the
  false branch's two steps left a comparison with the actual three steps
  on the left and two on the right. Restoring the true branch price
  closed the same path automatically.

## Final check

The public file matched the successful candidate. A fresh copy with
only private checks appended passed `lean -j2` in the pinned WSL
environment with `LEAN_NUM_THREADS=1` under the exclusive slot 2 lock.
The production file needed no option changes. The extra skip check
warned about its unused `fp` and the unreachable final `all_goals done`
after automatic closure.

`#print axioms` for `Visit.measured`, `Visit.executeAt`, `Visit.execute`,
`chmin_total`, `layer_le`, `Visit.price_le`, `price_affine`,
`storage_linear` and the private definitional equality reported only
`propext`, `Classical.choice` and `Quot.sound`. The launch, stack,
physical address and runtime claims are unchanged.

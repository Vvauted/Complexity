# R101 · A measured prefix fill

## Diagnostics and result

The checked guide passed with the pinned `BodyToll` import. No driver error remains. I ran the refusal cases without guards before relying on any guarded test.

| Raw change | Result |
| --- | --- |
| Omit the helper table | `no helper measurement for putId in program` |
| Give `put_eval` as the price witness | `expected a measured return at this slot` |
| Add the recursive slot alongside the valid helper | `the recursive body is accounted for separately` |
| Supply `fillMeasured` at `putId` | `the measurement is for another program or body` |
| List `putId` twice | `duplicate helper slot` |
| Leave k open in a scratch measurement widened to `putPrice + k` by `ArenaReturns.mono` | `supply the parameters that determine the helper's work`. Supplying zero succeeded. |
| Omit the successful store | The write/return sequence remained as an `ArenaReturns` goal with an unassigned charge. |
| Omit the value or returned index bound | `case valueFits ⊢ v < 2 ^ w` or `case tail.fits ⊢ i < 2 ^ w` |
| Omit the recursive pair | `no pair for fillId on heap mid`. The remaining pair described a different callee. |

The source proof initially reported `simp made no progress` on `Array.getElem_set_ne _ _ same`. Giving both index bounds from `inside` and `hj` solved that step. Rewriting the condition in `if j < i + 1 then v else a[j]` by `rw` failed with “motive is not type correct” because of the dependent decision. `simp only` with the order equivalence worked.

## Check the recurrence

With both pairs present, cutting the budget to `toll` or `(i + 1) * toll + (toll - 1)` made `ram_bound [toll]` report “failed”. In each run with the last tactic omitted, only `case budget` remained. The actual left side at the successor was

```lean
primCodeSize (Prim.eq (Atom.var Var.here.there) (Atom.nat 0)) +
  (primCodeSize (Prim.sub (Atom.var Var.here.there.there) (Atom.nat 1)) +
    (callCost program putId (putPrice + 2) +
      (callCost program fillId ((i + 1) * toll + 2) + (2 * fieldCount Ty.nat + 2))) + 2)
```

The printed coefficient uses `callCost program fillId (0 + 2)` inside the maximum with the empty branch. The raw goal above includes the actual child bound. Scratch verified equality of that left side with `(i + 1) * toll + toll` on the reached goal by `callCost_eq_add` and induction on the child charge. Simplifying successor additions also rewrote fixed constants and left an unused hypothesis. `omega` solved the successor after the reflexive base case. Lean then proved that the full expression exceeds both reduced budgets for every i using positivity of `toll`. This checks the proposed recurrence against the supplied child certificate. It makes no claim that the certificate is a tight lower bound on runtime.

## Design

A source program fills the first n cells of an arbitrary natural-number buffer from right to left. A helper stores v at the last index and returns that index. The recursive call uses the returned index as the length and starts on the heap left by the store. The zero path returns immediately. This gives one local store charge and a recursive body with a guarded choice and two distinct calls.

## What the author supplies

The source induction in `fill_eval` uses `Contents.write_exists` at index i, then applies its hypothesis on the resulting heap and updated array. `heap_frame` composes the outside observations. The equality of the written and observed indices determines whether the final read uses the new value or the old one. No word or time bound enters this proof.

The measured induction repeats the choice of the actual store witness and the shorter prefix bound. It reuses the source equations at that heap and the child measurement at depth i. `seen.size_eq` connects the index proof to the word bound. The fixed guard, store, return and call charges come from the rules. The author supplies the recurrence `(n + 1) * toll`, the depth n and `Nat.succ_mul` for the final comparison. Both cursor arguments are identical and the width, limit and starting cursor are arbitrary. There is no separate layer theorem, generated branch expression, private adapter or change to an existing statement.

## Checks

The guide retains guarded checks for a missing helper, the recursive slot listed as a helper and a missing child pair. I also ran unguarded variants in private scratch. The store coefficient plus flag initialization agrees by `rfl` with the independent `function_cost%` price. This guide proves a returning body bound. It assumes no particular launch or extra space.

I checked a copy of the Windows chapter with the extra scratch checks above in the private WSL directory under the exclusive slot 2 lock, `LEAN_NUM_THREADS=1 lake env lean -j2` from the pinned workspace. The final run exited successfully without warnings. `#print axioms` reported none for `putPrice`. It reported only `propext`, `Classical.choice` and `Quot.sound` for `put_eval`, `fill_eval`, `putMeasured`, `toll` and `fillMeasured`. No shared build or registration changes.

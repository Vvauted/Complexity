# R97 — measured decisions on two independent paths

## Splay at a nonzero root

Private checks import `Examples.Language.Splay.Program` and the published
`MeasureTactic`. They use the generated `Implementation.splayBody` and
`splay_args` at depth zero with the same entry and exit cursor. The input
includes a current `h.read keys root = .ok value`, positive root and the
word ranges for the operands and descriptors used. These are conditional
body measurements. They do not replace a representation or launch proof.

| Observation about the query | Additional successful reads at the same root | Core bound |
| --- | --- | --- |
| `query < value` | left link is zero | 34 |
| `value < query` | right link is zero | 40 |
| `query = value` | none | 27 |
| unknown | both links are zero | 40 |

`arena_measure` alone closed the known comparisons after the key read.
Equality also let the loaded value's bound discharge the query range.
For the unknown comparison, `arena_measure using [ends]` exposed the
conjunction of both link reads. The nonzero root check, key read and
first comparison contribute 15. A link read, zero test and direct
return cost 16. Including the two directional charges gives
`15 + max (16 + 3) (4 + max (16 + 3) (4 + 2) + 2)`.
An open price chosen before introducing the inputs reduced to 40 by
`rfl`. This is a maximum over alternatives, with no charge for a
recursive visit or rotation on these paths.

## Refusals

* In separate unguarded checks, 33 on the left path and 39 with unknown
  order both left `case budget`. The displayed left side still contained
  `primCodeSize`, `readCodeSize` and field counts. The unknown case
  displayed both maxima. The failed comparisons reduce to `34 ≤ 33` and
  `40 ≤ 39`. A reduced arithmetic display would make these easier to read.
* Clearing `query < value` with only the left link available exposed
  `case rest.body.body.rest.noRun.rest.yesRun`, with `¬query < value`
  and `value < query`. The outstanding `ArenaReturns` starts at the
  right-link read and the budget retains an open child price. A cheaper
  allowance cannot choose the left path. Exposing only `ends.1` also
  failed to complete the unknown-order proof at 40.
* Clearing the loaded word bound left `⊢ value < 2 ^ w` at the read
  and `⊢ query < 2 ^ w ∧ value < 2 ^ w` at the comparison.

## Maximum by bisection

On `Examples.Language.PeakCompiled`'s `Run` at length one,
`arena_measure using [obs.read hi]` closed the core bound 22 with the
original descriptor, array and width evidence. For `2 ≤ n`, the driver
skipped both base cases and stopped at the first child. Two ordinary
`arena_call using` steps with the respective child measurements and
`peak_total a` resumed execution. The child proofs already carry their
element checks, so no additional pointwise range hypothesis was used on
this path. The author still supplies the two child judgments, interval
arithmetic, `depth_half` and the final `case budget => ram_bound`.

Writing `C z` for `callCost Divide.program Divide.peakId (z + 2)`, the
checked recursive price was `C x + (C y + 11) + 28`. The unknown final
comparison contributes `4 + max (4 + 3) (4 + 2)`. The leading tests and
interval arithmetic contribute 28. No call contract or execution bound
was inferred from the branch alone.

The final private module passed without warnings under the slot 1 lock,
pinned WSL imports, `LEAN_NUM_THREADS=1`, `lean -j2` and unchanged options.
Scratch `#print axioms` on the four Splay paths, the inferred price and
both Peak paths reported only `propext`, `Classical.choice` and
`Quot.sound`. No public Lean edit or shared build.

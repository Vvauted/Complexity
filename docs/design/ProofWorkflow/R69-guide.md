# R69 and R70 checked work and depth guide

## Design

The decimal encoder already has two sequential helper calls, so the
guide uses it for fixed budget names. Its call graph has no recursion.
For the descent proof I imported the public `Examples.Language.WorkDepth`
counter and used its original body, input predicate and run function.
No new source program or private call adapter was needed.

## Recursive allowance

`emitted` names `sourceCodeSize` on the actual counter body with the
lowered program's callee locals. The proposed `layer` adds the fixed
cost of calling that counter. One equation before induction suffices.

```lean
ram_cost_eq expanded := layer [emitted]
```

The left side keeps the common multiplier. The right exposes the
compiler's size equations. The new guide theorem checks the conservative
work allowance `(run values key len + 1) * layer + 2` and the original
depth `run values key len`. The extra layer covers stopping and the
outer addition covers initialization. The published tighter theorem
is unchanged. No numeric replacement for the emitted size is used.

The author still chooses the coefficient, discharges the last index
bound, converts the lookup guard and obtains the actual heap read.
`run.induct_unfolding` supplies progress and the recursive certificate.
`ram_source_bounds +local` checks every path. The separate `charge`
example isolates the child comparison under symbolic strict progress.
It is a demonstration, not a premise of the scan proof.

The no-hint form `ram_cost_eq fixed := emitted` runs outside the
failure guard. With only that size per layer, the child comparison
fails even for a one-step descent. The closed theorem `insufficient`
also proves by `decide` that the emitted size is smaller than the
call charge with initialization alone. With the full coefficient,
clearing progress prevents `ram_bound` from closing the comparison.
An additional scratch guard rejected an undetermined natural price.

## Uniform encoder

The fixed budget uses both inferred leaf budgets. The guide keeps the
inferred price and names the peak as the larger helper depth plus one.
`encoder.named encoder.price.val sharedDepth` checks both equalities
without projection lemmas. The original input-sensitive proofs and
their controls remain intact. The uniform theorem concerns successful
realizations and provides no termination or safety premise.

Three `#check_failure` controls reject zero internal depth, subtracting
initialization from the function price, and omitting the units helper
from budget inference. No call is erased to obtain a smaller price.

## Validation

The complete chapter passed in private WSL scratch against the public
r69-70-api modules with the slot 2 exclusive lock, `LEAN_NUM_THREADS=1`
and `lean -j2`. The final check exited 0. Scratch `#print axioms` for
`packPair`, `checkLimits`, `uniform`, `insufficient`, `charge` and
`scan` reported only `propext`, `Classical.choice` and `Quot.sound`.
The checked file matched the Windows chapter after removing scratch
commands and normalizing line endings and blank lines. No shared build
or proof setting changed.

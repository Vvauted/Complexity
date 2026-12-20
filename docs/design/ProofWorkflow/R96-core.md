# R96 — transfer from local charges to measured steps

The public module `Complexity.Analysis.AmortizedTransfer` adds
`Finset.sum_range_transfer_le` and `Finset.sum_range_transfer_const_le`.
Both use `{α : Type*} [Semiring α] [PartialOrder α] [IsOrderedCancelAddMonoid α] [ZeroLEOneClass α]`.
The shared implicit arguments are `{m K c b : Nat} {steps units : Nat → Nat}`,
then `{charge potential : Nat → α}` or `{charge : α} {potential : Nat → α}`.
Both take `cost` followed by `localBound`.

Sum the measured inequality in Nat, counting the fixed overhead even
when the scale is zero. Cast the resulting inequality by taking natural
multiples of the nonnegative unit. Apply `sum_range_add_potential_le`
once to the cast units and the unscaled potential, then scale the
inequality by `K` using monotonicity of repeated addition. The constant
version factors the charge sum with the fixed allowance. Both retain
the final credit on the left and the initial credit on the right.
Neither needs commutative multiplication or nonnegative potentials.

The author must still justify the actual step bound and prove the local
potential inequality on the same indices. Discarding the final credit
requires a separate argument. No execution rule or additional summation
interface was introduced.

## Checks

The initial import probe with `Amortized` and
`Mathlib.Algebra.BigOperators.Ring.Finset` found no `Nat.cast_mono`
or `ZeroLEOneClass`. Adding `Mathlib.Algebra.Order.Ring.Defs` supplied
the order assumption. The proof uses `nsmul_le_nsmul_left` and
`nsmul_le_nsmul_right` with `nsmul_eq_mul`. The original module and its
imports are unchanged.

The final module compiled privately with pinned WSL imports. A separate
checker imported its private object and `Mathlib.Data.Real.Basic` and
confirmed both signatures at both ℕ and ℝ. A varying natural charge
used all named arguments with arbitrary `b`. The real constant case
accepted `(b := 0)` with a cost premise ending at `K * (units i + c)`
by definitional equality. The conclusion simplified with
`simpa only [Nat.cast_zero, mul_zero, add_zero]`. Both `#print axioms`
checks reported only `propext`, `Classical.choice` and `Quot.sound`.

The empty range instantiated directly with the two vacuous premises.
In a separate negative checker, using the varying theorem at a type
omitting `m * b` or omitting `potential 0` inside the scale gave
`Type mismatch` in each case, with both terms retained in the inferred
bound. These are checks on direct use of the conclusion. No additional
inequality was supplied. Each invocation used the slot 1 lock,
`LEAN_NUM_THREADS=1`, `lean -j2` and unchanged settings. No shared build.

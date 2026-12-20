# R103 Single-step transfer

**Ready for the driver.** The full module and a named-argument ℕ
application passed in WSL slot 1. `#check @Finset.transfer_step_mul_le`
confirmed the literal product. `#print axioms` reported only `propext`,
`Classical.choice` and `Quot.sound`.

`Finset.transfer_step_mul_le cost localBound` takes the same arguments
except `b`. The literal premise is `steps ≤ K * (units + c)` and the right
side is `K * (charge + c) + K * before` with casts. The access author
encountered the recursion limit matching a large instruction factor
against a product plus zero. This specialization inserts the zero by
`Nat.le_trans` and removes it inside the abstract theorem, before the
caller supplies that factor.
The first check reported `Unknown constant Nat.le.trans`. The corrected
check uses the pinned library spelling `Nat.le_trans`.

`Finset.transfer_step_le cost localBound` in
`Complexity.Analysis.AmortizedTransfer` uses the existing imports and
type classes. Its implicit data are `{steps units K c b : Nat}` and
`{before after charge : α}`. The result keeps the right side grouped
as `(K * (charge + c) + b) + K * before` with the natural casts.
The two existing sum theorems are unchanged.

The proof casts the measured step inequality by taking natural multiples
of the nonnegative unit. It adds the final scaled credit, moves the
separate overhead to the outside on both sides and scales the local
inequality with its allowance by repeated addition. This requires no
sign condition on either credit. The author still supplies the actual
step bound and the additive local inequality for the same units.
Converting a difference and aligning successive endpoints remain separate.

## Private checks

The full module compiled in WSL slot 1. A private importer checked
all named arguments over ℕ, direct positional use over ℝ and a real
conclusion with `b := 0` and no trailing zero in the cost premise.
`#check @Finset.transfer_step_le` confirmed the signature.
`#print axioms` reported only `propext`, `Classical.choice` and
`Quot.sound` for the new theorem and both sum theorems.

The negative importer produced five expected errors. Omitting either
`b` or `c` gave `Type mismatch` at the real conclusion. Reversing the
credits required `↑units + before ≤ charge + after`. Increasing the units
in the cost required `↑(units + 1) + after ≤ charge + before`. Passing
`units + after - before ≤ charge` directly over ℕ required the additive
premise instead. This last check concerns the argument type only.

Lean also checked a tight natural example with `steps = 13`, `units = 3`,
`K = 2`, `c = 2`, `b = 3`, `before = 2`, `after = 1` and `charge = 2`.
Dropping either allowance or swapping credits makes the result false.
Separately, `1 + 0 ≤ 0 + 1` holds while `1 + (0 - 1) ≤ 0` fails in ℕ,
so moving subtraction inside the potential term can lose credit.
All invocations used the exclusive slot 1 lock, pinned dependencies,
`LEAN_NUM_THREADS=1`, `lean -j2` and unchanged settings.

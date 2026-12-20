# R81 Peak contract selection

## First result on r81-select

Both forms failed with `expected a determined selected call input`.
In the full induction, the original exact domain, contents and interval
bound were unchanged. At the recursive body the reproducer is

```lean
have right := ih _ (sub_half_lt two) (lo := lo + n / 2) (by omega)
have left := ih _ (half_lt two) (lo := lo) (by omega)
have room := depth_half two
ram_source_calls +local using [peak_total a]
refine le_trans ?_ (work_half toll two)
ram_bound [toll, layer]
```

The first error is on the call tactic. The independent recursive case
with local child instances of `peak_bounds` failed on the term itself

```lean
let budget := function_budget% Divide.program Divide.peakId on
  (fun args heap => args = Divide.peak_args xs lo n ∧ heap = h) +local using [peak_total a]
```

The subsequent comparison errors do not establish a separate failure.
The public proof stayed ordered during this first probe.

## First call diagnostic

In isolated slot 1, a private inspection of the first reached call used
`LocalBounds.pairSelector`, `CallPrefix.reach` and `CallInputs.applyPair`
on the original domain. The functional input was a determined conjunction.
The remaining goals included a `StmtWorkDepth` continuation with unknown
prices and an anonymous `Nat` goal. Trying to close that number as an input
reproduced the exact error. The selected contract did not lack an interval
premise. The driver needs to defer non-propositional price holes until
the final continuation has supplied its prices. The existing ordered
induction passed separately and `#print axioms peak_bounds` reported
only `propext`, `Classical.choice` and `Quot.sound`.

## Accepted on r81-data

The original reproducer now passes unchanged. The public induction in
`PeakBudget.lean` imports `LocalCalls` and introduces the right interval
first. The actual first call selects the left resource proof. The second
uses the right proof on the heap preserved by the first postcondition.
Both use the single supplied `peak_total a`. No extra entry equations or
price hints were required. The ordered package regression remains intact.
The author still proves decrease and interval legality, gives
`depth_half two`, and compares work with `work_half toll two` followed
by `ram_bound [toll, layer]`. The leaves and the theorem are unchanged.

The private recursive case inferred the budget with the term above.
`FunctionWorkDepth.mono_bound budget.property` then recovered the same
function prices on that exact domain. Work used `Nat.add_le_add_right`
for initialization and the same split and arithmetic proof. With
`depth_half two` in scope, plain `ram_bound` reported `failed` on the
separate depth comparison. `ram_bound [budget]` passed there. The direct
induction does not need this hint.

Private controls verified the following outcomes at the first call.

* Removing the left child left the right resource domain. The actual
  arguments `xs, lo, n / 2` did not match `xs, lo + n / 2, n - n / 2`.
* Weakening the left price from body work plus two to plus three while
  keeping both proofs available produced `multiple applicable resource
  contracts for Divide.peakId, select one with ram_source_calls using`.
* Supplying `[left, peak_total a, peak_total a]` with both children in
  context completed the proof. Repeated identical contracts were accepted.

The final isolated WSL slot 1 check passed with the pinned public path,
exclusive lock, `LEAN_NUM_THREADS=1` and `lean -j2`. Scratch
`#print axioms` gave only `propext`, `Classical.choice` and `Quot.sound`
for `peak_bounds`, `packaged`, the inferred case and the selection controls.

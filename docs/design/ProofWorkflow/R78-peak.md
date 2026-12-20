# R78 paired bisection step

## Checked setting

`Examples.Language.PeakCompiled` already proves a measured recurrence.
`layer x y` prices the body including both recursive dispatches. Its
`layer_le` unfolds `callCost` and `Ram.LocalCompiler.Function.callSteps_eq`
before `omega`. The proof of `measured` supplies the two smaller runs,
`depth_half` and `work_half`. The entry price for execution separately
includes launch, initialization and halt.

In private scratch I used the published `Divide.peakId`, `peak_total a`,
`toll` and `Complexity.BinarySplit` lemmas. For fixed `xs` and `h` the
interval certificate at `lo,n` was exactly

```lean
FunctionWorkDepth Divide.program Divide.peakId
  (fun args heap => args = Divide.peak_args xs lo n ∧ heap = h)
  (fun _ _ => work toll n + 2) (fun _ _ => depth n)
```

The recursive step assumes `2 ≤ n`, `xs.Contents h a`, `lo + n ≤ a.size`
and certificates at `lo,n / 2` and `lo + n / 2,n - n / 2` respectively.
It proves the parent certificate on the same buffer and heap. With those
certificates exposed as `left` and `right`, the following worked.

```lean
have split := work_half toll two
have room := depth_half two
apply FunctionWorkDepth.of_stmt
rintro _ _ ⟨rfl, rfl⟩
ram_source_calls using [(left, peak_total a), (right, peak_total a)]
case budget =>
  refine le_trans ?_ split
  ram_bound [toll, layer]
```

## What the solver proved

The driver selected both nonleaf tests, followed the three computed
arguments and solved both exact resource entries and both interval
preconditions. The first total contract supplies the heap equality for
the second call. The last comparison can use the maximum of both return
branches. The capacity comparison closed with `room`. The child depths
each incur one level and sequential use takes their maximum.

With only `split` and `room`, work remained open. The target contained
two `callCost Divide.program Divide.peakId (work toll childSize + 2)`
terms, both tests, division, addition, subtraction and the final comparison
with its maximum return cost. The right side was `work toll n`. The
initialization of the parent was already handled by `of_stmt`.
The recurrence inequality makes the mathematical allowance visible.
`ram_bound [toll, layer]` then sees both charged calls and the fixed calls
inside the allowance. No `FunctionWorkDepth.mono_bound`, private pricing
lemma or change of coefficient was needed.

A second checked route used `((layer_le _ _).trans split)` as the upper
bound and `ram_bound [layer]` for the residual. Explicitly simplifying
`layer`, `callCost` and `Ram.LocalCompiler.Function.callSteps_eq` followed
by `omega` also worked. The first route avoids those compiler names.

## Where automation could help

* `ram_cost_eq fixed := toll [layer]` alone left the work goal open.
  The fixed equation includes `fieldCount Ty.nat` and twice the charge
  at body price 2. With `simp only [fieldCount] at fixed` and
  `have charge := callCost_eq_add Divide.program Divide.peakId 2`
  before the chain, the driver closed everything. The joint fix was
  checked. Necessity of each change separately was not established.
  `BoundArithmetic.callEquations` currently searches the comparison.
  Normalizing known widths and collecting same-function call equations
  also in an explicitly selected cost equation would remove this work.
  Keep the recurrence and depth inequalities explicit.
* Packaging the exact children as local `FunctionBudgetOn` values and
  passing their `.property` projections preserved the entries. Bare
  arithmetic then left both comparisons open. The checked fixes were
  `ram_bound [first, second]` for capacity and, after applying `split`,
  `ram_bound [first, second, toll, layer]` for work. Exposing projections
  of local budget constructors would help. A single uniform pair of
  prices for all lengths does not express the two induction hypotheses.
  The direct size-indexed certificates already suffice.

## Controls and scope

With the same budget finish, reversing the certificates or clearing
the contents observation failed to complete the proof. The positive
control passed. A redundant final `done` in that control produced an
unused-tactic warning. The final direct and packaged checks passed
without diagnostics. Isolated WSL slot 1 used the pinned public path,
exclusive lock, `LEAN_NUM_THREADS=1` and `lean -j2`. Successful
`#print axioms` reports for the recurrence proofs contained only
`propext`, `Classical.choice` and `Quot.sound`.

This is the recursive case of a conditional bound. A full induction
still needs the leaves and smaller-child proofs. The existing measured
client separately needs word room, contents and element bounds, and
the launch supplies the machine and stack conditions for execution.
No measured execution was inferred from the paired result.

## Full induction before r78-solver

`Examples/Language/PeakBudget.lean` now proves `peak_bounds` directly for
every legal interval. It imports the existing measured example for its
unchanged program, total contract, layer and toll, plus `CallInputs`.
The only external premises are contents at the specified heap and
`lo + n ≤ a.size`. The resource domain fixes the exact argument environment
and heap. The returned work is `work toll n + 2` and depth is `depth n`.

Strong induction generalizes the offset. `half_lt` and `sub_half_lt`
justify the two instances and arithmetic proves their interval bounds.
The recursive step uses the direct proof above with `work_half` supplied
after the chain. For the two leaves, splitting into zero and one followed
by `ram_source_bounds simp [work_zero, work_one, toll, layer]` suffices.
The singleton resource proof requires no manual read equation. The
separate measured execution still needs a valid access and word evidence.

The public proof passed under the same locked slot 1 settings. A separate
scratch check used the public theorem for both children. Reversing the
children, clearing the observed contents after specializing both child
bounds, and omitting the second pair all failed to complete the step.
The intended order with the evidence present closed it.

The exact statement of `PeakCompiled.layer_le` also passed privately with
just `ram_bound [toll, layer]` in the presence of the arithmetic tactic.
This can replace explicit unfolding of the backend and `omega` there.
The measured proof would still need its execution witnesses. No measured
file changed. Both the full induction and the alternate layer comparison
reported only `propext`, `Classical.choice` and `Quot.sound` via
`#print axioms`.

## r78-solver on local packages

The unchanged induction passed again. In a private recursive body proof
I specialized `peak_bounds` at the two legal subintervals and put each
in a local `FunctionBudgetOn` with the original exact arguments and heap.
The parent body still requests `work toll n` and `depth n`.

```lean
have room := depth_half two
ram_source_calls using [(first.property, peak_total a), (second.property, peak_total a)]
refine le_trans ?_ (work_half toll two)
ram_bound [toll, layer]
```

The inputs and capacity closed without package hints. The last line
reported `failed`. With that line optional, the only open comparison
was the local charges plus `callCost Divide.program Divide.peakId first.work`
and the analogous `second.work` against
`work toll (n / 2) + work toll (n - n / 2) + toll`.

In a separate scratch diagnostic I ran the public
`BoundArithmetic.convertBudgets` on that original comparison, checked
the replacement with `replaceTargetDefEq`, then used the same
`ram_bound [toll, layer]`. This passed. The operands became
`work toll (n / 2) + 2` and `work toll (n - n / 2) + 2`. The existing
fallback simplifies before conversion. Retry from the original comparison
with conversion before simplification so the same hints cover newly
exposed prices. No client change was made. The locked diagnostic reported
only `propext`, `Classical.choice` and `Quot.sound` for the packaged proof
and the direct theorem. The unassisted package proof remains open on this
build.

## r78-align

The unchanged direct induction and the previously blocked local package
proof both passed. The exact argument and heap predicates are unchanged.
With `depth_half two` in scope the chain solved capacity. After
`work_half toll two`, the work goal closed with `ram_bound [toll, layer]`.
No explicit conversion, package hints or backend equations were required.

The compact private regression in `PeakBudget.lean` reuses `peak_bounds`
at each child and feeds both local `.property` proofs to the same pair of
calls. It checks the parent body at `work toll n` and `depth n`.
Lean rejected bounding the first projected price by its body work plus
one and fitting the maximum child depth plus one into `depth n - 1`.
These are checks on the derived prices. They make no claim about minimal
execution costs.

Both the original probe and compact regression passed in isolated slot 1
under the shared lock with the pinned settings. `#print axioms` for
`peak_bounds` and `packaged` reported only `propext`, `Classical.choice`
and `Quot.sound`. The measured source file remains unchanged.

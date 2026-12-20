# R55 domain budgets

## Decision

`FunctionPrice` and `FunctionDepth` fix the predicate to true.
`FunctionBudget` packages those separate certificates. `FunctionWorkDepth`
allows a predicate but also lets both bounds inspect the environment and
heap. The new `FunctionBudgetOn` selects two natural numbers before those
arguments and packages the existing paired proof on the chosen domain.
It imports only `WorkDepth`. It adds no execution relation or tactics.

## Inference and reuse

Checked the unchanged new module with the pinned public WSL path in
`agents/r55-budget`, using the exclusive shared lock, one job at a time,
`LEAN_NUM_THREADS=1` and `lean -j2`. Scratch copies added the public
`QuotientWindow` and `WorkDepthTactic` imports for consumer checks.
The paired proof for `Ops.hoursId` used the true domain and no helper.
The wrapper used the following shape.

```lean
def hourOn (start : Nat) : FunctionBudgetOn Ops.program Ops.hourId
    (fun args _ => args.head = start) :=
  ⟨_, _, by
    ram_source_bounds_intro
    intro _ _
    ram_source_bounds_step using [hoursOn.property] <;> exact Nat.le_refl _⟩
```

Both holes were created before the argument and heap introductions.
The existing `FunctionWorkDepth.of_stmt` path inferred initialization
without an extra lemma. By `rfl`, the wrapper work equals
`hourBudget.price.val` and its depth equals 1. No private adapter,
environment reconstruction or manually priced instruction was needed.
A second check used `mono_bound` to increase both bounds by the external
parameter `start` with `Nat.le_add_right`. It also passed.
Scratch `#print axioms` for `FunctionBudgetOn` and `hourOn` reported only
`propext`, `Classical.choice` and `Quot.sound`.

## Rejected witnesses and scope

Three separate constructor checks used the existing uniform hour proof.
After introducing a realized return, extending the work bound by its
width `w` or by `args.head` failed in `Nat.le_trans`. Extending depth by
`args.head` failed in `RealizedExec.mono_depth`. Each application expected
an inequality against a constant outer hole and received a right side
mentioning a later local. This checks the scope of synthesis. A caller
can still parameterize a declaration by any external number, but must
prove its bounds at every execution width and every admitted entry.

The author still supplies a sufficient domain, mathematical parameters
and callee evidence. Source totality, realization, placement and launch
requirements remain separate. Nonuniform continuation prices require
their own uniform estimate or the original indexed interface. Structural
automation, recursive and mutable consumers, and shared builds remain
with their respective owners.

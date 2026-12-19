# R33 local contracts for a finite series

## Design and division of work

This part of [R33](R33.md) uses the trace author's `ArenaSeries.Call` and
`Run`. It supplies the list induction and arithmetic. Address containment
and concrete launch proofs belong to the footprint and client modules.
The planning split is 25% arrays and frames, 25% evidence reuse, 20% calls,
15% control flow, 10% bounds and 5% diagnostics and documentation. This
part concentrates on reuse and calls because the same returned state must
support both the next launch and cancellation of the intermediate potential.

## Using the rule

Import `Complexity.Computability.Ram.Compiler.Language.Arena.Series.Amortized`.
For each current model `m`, request `r` and actual state `s`, assume
`inv m s` and `allowed m r`. Supply a `call : plan.Call m r s` together with

1. `inv (plan.next m r) call.next`,
2. `call.outcome.result.steps + potential (plan.next m r) ≤ potential m + charge m r`,
3. `call.depth + 1 ≤ cap`.

With the initial invariant and `plan.Legal allowed m rs`, use

```lean
obtain ⟨final, steps, accesses, frames, run, preserved, cost, peak⟩ :=
  plan.run_amortized potential charge step initial legal
```

The proof follows `plan.next` and the complete `call.next` simultaneously.
The empty schedule costs zero and retains the initial potential. Each cons
cancels only the shared intermediate potential, giving

```lean
steps + potential (plan.finish m rs) ≤ potential m + plan.charges charge m rs
```

`charges` adds the current charge before recurring at the updated model.
`run` retains the exact sum, union and maximum, and `peak` proves
`frames ≤ cap`. Each call can admit a different depth. A common upper
bound on admitted frames does not measure live memory.

For a local `call.outcome.result.steps ≤ charge m r`, use
`plan.run_bound charge step initial legal`. This specializes the first rule
at zero potential. For constant charge `fun _ _ => n`, `charges_const`
simplifies the sum to `rs.length * n`.

## Proof effort and boundaries

The caller previously had to thread the returned memory, split legality,
construct a suffix run, combine its accounting and prove cancellation.
One shared induction handles all five. There is no private adapter or
suffix premise. The caller still establishes the initial representation,
legality, local result and preservation, actual launch and execution
(including word, placement, alias and capacity conditions), and the two
local inequalities. Both potential and charge are natural numbers indexed
by the mathematical model, with charge also depending on the request.
Physical observations needed for pricing must be related to that model
through the invariant. The driver and preparation remain excluded.

`run.source` erases resources at the actual heap endpoints. Source
correctness and termination remain independent obligations. The rule
cannot extract a local instruction bound from a return-value theorem.

## Verification

Direct locked WSL `lean -j2 -o` checks of `Series.lean` and then
`Series/Amortized.lean` passed in the assigned scratch. The first sandbox
WSL launch returned `E_ACCESSDENIED`. The approved retry succeeded.
A separate locked stdin probe imported the compiled module, applied
`run_bound` with a constant price, retained the final invariant, used
`run.source` and closed the linear estimate by simplification.
Before introducing legality it checked the following failure with only
the local rule and initial invariant available.

```lean
fail_if_success have := plan.run_bound (fun _ _ => n) step hi (rs := rs) (by assumption)
```

This checks that Lean still demands the missing legality proof in that
context. Concrete safety failures and program results are separate client
checks. The axiom audit reported `propext` and `Quot.sound` for
`charges_const`, plus `Classical.choice` for `run_amortized` and `run_bound`.
A useful next check is whether clients joining separately priced prefixes
via `Run.append` also need a shared charge-splitting lemma.

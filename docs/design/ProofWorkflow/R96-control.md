# R96 natural credits for a changing stack

## Choice and cost boundary

I inspected OfferSeries, SegmentBeatsSeries and AmortizedClear. Offer has
a uniform single-cell price. The cap series already has an amortized tree
proof. I chose the existing stack workload in `Examples.Ram.AmortizedClear`.
A push adds a live cell. A clear overwrites every live cell. Each execution
also consumes an input word and decrements the counter.

The guide takes consecutive `LocalMeasuredExec 3 [] H depth body` witnesses
and exactly the entry facts needed by `body_contract`. It keeps positive
word width, heap fit, input encoding, remaining count, spare capacity and
the prefix representation. `LocalMeasuredExec.deterministic` identifies
the recorded count and next state with the contract witnesses. The sum
covers body executions only. It excludes the outer loop guards and jumps.

## Accounting

The measured bounds are 15 for push and `10 * height + 9` for clear.
With `K = 2`, `c = 2`, `b = 5`, the four common branch steps are inside
the scale. Reading a command and updating the counter cost one and four
steps outside it. The variable units are three on push and five per
live cell on clear. Five credits per live cell give charges eight and
zero respectively. The local inequality is just the two cases of
`advance` using the contract postcondition.

## Private controls before driver integration

The measured premise and local inequality passed together under the slot 1
lock. In separate scratch I constructed two consecutive measured executions
at width three, heap limit two and depth zero. A push from empty costs
exactly 15 and a clear of its resulting heap costs exactly 19. The first
constructor proof failed because an assignment of a binary expression
needs both operand read proofs. Supplying the pair discharged that safety
condition. The heap prefix at the intermediate state follows by
`Prefix.push`.

The push leaves ten steps of credit. A clear without that entry credit
would require `19 ≤ 9`. Omitting the five unscaled steps per body would
require `34 ≤ 24` over the pair. Lean checked both negations. The two
execution proofs used only `propext` and `Quot.sound`. The arithmetic
checks used no axioms. The prefix and general local proofs also used
`Classical.choice`.

## Driver integration

The first `amortized_bound` application left the expected single local
goal. A direct `rw` could not find `height (s (i + 1))` under
`(fun i => 5 * height (s i)) (i + 1)`. Using
`simp only [Nat.cast_id, (one i hi).2]` exposes the boundary credit
and applies the recorded height equation. The only remaining calculation
is the two command cases. The tactic handles the sum, scaling, fixed
allowances and telescoping. There are no private execution adapters.

The separate arithmetic control used arbitrary Nat-valued `fees` and
`credit`. The initial driver rejected this equivalent rearrangement
with `the total must include the initial potential and all fixed charges`.

```lean
↑2 * ((∑ i ∈ range m, fees i) + ↑m * ↑2 + credit 0) + ↑m * ↑5 ≤
  2 * (∑ i ∈ range m, fees i) + 9 * m + 2 * credit 0
```

I verified the comparison separately with `simp only [Nat.cast_id]`,
`apply le_of_eq` and `ring`. The guide keeps the two types of overhead
visible in the theorem statement.

## Acceptance and refusals

* The general statement applied to the two consecutive exact executions
  using their actual states, counts and prefix proofs. The empty series
  retained arbitrary initial credit with no step proof beyond impossibility
  of an index below zero.
* Passing only the execution relation gave `expected a step bound over natural numbers`.
  Shifting the index of the steps or changing the number of commands
  produced a type mismatch at `le_trans`.
* Deleting the five-step overhead or initial credit failed the total
  comparison. Dropping final credit from the target failed the left-hand
  match. For Nat, weakening the result separately with `Nat.le_add_right`
  passed and makes this loss of reusable credit explicit.

I checked the saved chapter and private controls against the published
WSL driver under the exclusive slot 1 lock with
`LEAN_NUM_THREADS=1 lake env lean -j2`. The successful checks exited
normally. `#print axioms` on `body_steps`, its application to the pair,
the empty series, the endpoint comparison and explicit weakening reported
only `propext`, `Classical.choice` and `Quot.sound`. No proof options,
imports outside the new chapter or shared builds changed.

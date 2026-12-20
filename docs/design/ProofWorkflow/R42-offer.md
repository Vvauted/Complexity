# R42 conditional updates on a borrowed view

## Carryover and design

The prior history proved each old value, cell update, resulting contents
and step bound. Prefix observations, frames, repeated offers and rejection
of illegal indices already followed. It had no distinct-address theorem.
This round focuses on evidence reuse, mutation and composition within the
25/25/20/15/10/5 reference.

Use `lower_history_within contents memory capacity legal fits` to get
`⟨history, kept⟩`. The existing transition uses `lowerBudget.execute_within`
once and passes `result.Within 0` to `exists_history_with`. The old
`lower_history` forgets the evidence. `lower_prefix_space history kept le`
applies `History.heapAccesses_card_le` to exactly the calls in `history.take le`.
Distinct touched words fit in the heap limit plus one reusable ABI frame.
Host preparation is excluded. This is neither an exact live-space estimate
nor a count of writes alone.

## Author cost and remaining work

OfferSeries grew from 89 to 102 lines (+13), OfferPrefix from 77 to 88
(+11), counting blanks and comments. The +24 includes the compatibility
projection and new conclusion. There is still one transition proof, no
private adapter, and two proof lines for the prefix bound. No client
reconstruction of measured execution, depth or step determinism was needed.
There was no previous client space proof to measure a line saving against.

The largest remaining routine proof is launch preparation. Authors supply
initial contents and memory, capacity, legal indices and fitting offers.
They recover the current model size from contents, transport the index
bound, derive word fit from the represented view length, name both word
facts for `ram_arguments`, and assemble the launch. A reusable improvement
would let argument checking recognize a legal index into a represented
view and infer its word fit. Incoming offer fit still needs separate evidence.
The update specification, choice of next model and cell invariant remain
algorithm work. Prefix restriction still transports the call index proof.

## Failures and validation

The first Lean run used the earlier shared FunctionBudget and could not
resolve `execute_within`. Retrying after the scoped dependency build fixed
it. Both locked scratch runs passed without Lean warnings and the coordinator
confirmed both shared builds. A scratch import of OfferPrefix combined
`lower_repeat`, an empty address union at length zero and a nonempty prefix
bound on one history. Two `fail_if_success` checks rejected reuse of the
available hypotheses when the index was changed to the view length or the
offer to `2 ^ w`. These test missing launch premises. The unchanged
`no_lower_history_of_out_of_bounds` proves actual impossibility for a bad index.

Scratch `#print axioms` reported only `propext`, `Classical.choice` and
`Quot.sound` for `lower_history_within`, `lower_history`, `lower_prefix_space`,
`lower_repeat` and `no_lower_history_of_out_of_bounds`.

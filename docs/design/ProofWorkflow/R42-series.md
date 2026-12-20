# R42 series selection

R41 recovered a bounded invocation and matched its duration to the recorded
run. The original series construction already selected the actual outcome
once, but published only its model postcondition alongside the history.

`plan.AdvancesWith limit placement count keep` adds one final conjunct on
that exact outcome. Use `obtain ⟨history, kept⟩ := plan.exists_history_with
start memory advance`. The existing choice and state recursion now serve
both APIs. The original `exists_history` adds `True` and drops the extra
proof. No fields, imports or machine steps were added.

For a property proved during transition, retrieving it takes `kept i hi`.
This saves a second derivation per call and a separate proof identifying
the witness. Restricting to a prefix needs only index transitivity. Authors
still choose the predicate, prove it on the selected execution, and supply
validity, memory and the model transition. A client that discards the
history must preserve evidence separately. This change alone proves no
physical bound. Application-level savings require integration checks.

The locked pinned WSL build passed. A scratch probe initially used the
reserved binder `prefix`. Renaming it to `shorter` let Lean check retention
for any `n ≤ count`, including zero, and the unchanged legacy constructor
type. Checked `History.source`, `run`, `returned` and `steps_pos`. Scratch
`#print axioms` for both constructors reported only `propext`,
`Classical.choice` and `Quot.sound`. A scratch `fail_if_success` confirmed
that plain `Advances` cannot supply the strengthened transition for
`keep := fun _ _ _ _ _ => False`. Only this rejection probe emitted unused
variable warnings because its attempted proof is discarded.

## Checked Switch guide

The manual now uses one `budget.execute_within` transition. The old
`exists_history` path projects away the extra conjunct in three proof
lines. The new example uses `kept` directly for the same history as the
instruction bounds and prefix inclusion. No replay, duration comparison or
per-call address proof remains in this client. The private launch still
checks Boolean ranges and memory. The author supplies capacity and proves
the source contract independently. Capacity alone gives no evidence of
actual nesting.

The scoped guide build passed on the first attempt against the published
modules. A separate scratch check of `advancesWithin`, `history`,
`heapAccesses_card_le` and `heapAccesses_take_subset` reported only
`propext`, `Classical.choice` and `Quot.sound`.

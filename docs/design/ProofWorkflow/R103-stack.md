# R103 · Prefixes of stack operations

## Diagnostics

No open blocker. The single step, arbitrary prefix, full history and explicit interface all passed with the latest pinned driver. Both local bindings and both literal-product proofs passed in private scratch.

The rebuild with `instantiateMVars` fixes both local bindings below. Pairing two actual consecutive commands gives a literal product with total allowance `2 * 9`. The transfer reached and checked both endpoints. Preparing the paired credit by `omega` first failed on the goal `units (cmd i) (s i) + units (cmd (i + 1)) (s (i + 1)) + 5 * height (s (i + 2)) ≤ charge (cmd i) + charge (cmd (i + 1)) + 5 * height (s i)`. It treated `height (s (i + 1 + 1))` and `height (s (i + 2))` as different atoms. Before invoking the driver, a reflexive rewrite of the second command’s height index by `show i + 1 + 1 = i + 2 by rfl` let `omega` close the local inequality. The final single-step trace was

```text
[Complexity.amortized] reading the cost and potential lemmas
[Complexity.amortized] transferring local inequalities
[Complexity.amortized] converting the local credit inequality
[Complexity.amortized] matching measured and amortized units
[Complexity.amortized] checking the two endpoints against the measured inequality
[Complexity.amortized] endpoint obligations generated
[Complexity.amortized] checking the arithmetic of an endpoint
[Complexity.amortized] checking the arithmetic of an endpoint
```

### Earlier local binding failures

The earlier reduced-transparency driver accepted a direct application `(costs i hi)`. It failed before converting the local inequality on a typed local binding. Without the annotation, `have recorded := costs i hi` gave “expected one measured cost inequality” at the same point. Both were retried unchanged and passed after the driver instantiated the local types.

```lean
-- ⊢ steps i + 10 * height (s (i + 1)) ≤ 9 + 2 * charge (cmd i) + 10 * height (s i)
have recorded : steps i ≤ 2 * (units (cmd i) (s i) + 2) + 5 := costs i hi
amortized_bound using recorded with (localBound i hi)
```

```text
error: expected a natural step count
[Complexity.amortized] reading the cost and potential lemmas
[Complexity.amortized] transferring local inequalities
```

## Design

Keep the existing `body_steps` statement for measured executions of `AmortizedClear.body`. Use `body_contract` and determinism once to get the step bound and the local additive inequality on the same adjacent states. A push costs three units and saves five. Clearing spends the five units saved for each live cell. One unit scales to two steps. Each operation also pays two scaled units and five unscaled steps. The credit at either endpoint is ten steps per live cell.

The public chapter uses the same `body_bounds` in the single operation, original total, arbitrary prefix, zero prefix and explicit `potential … charges …` proofs. Both the explicit and prefix examples normalize the total to `9 * k + 10 * height (s 0) + (∑ i ∈ range k, charge (cmd i)) * 2` for the corresponding length k. The empty prefix keeps credit at the same state on both sides.

The author still establishes the input, register count, heap prefix, word and capacity facts, the local height update and the stack credit law. Only the measured contract connects these facts to the steps of the recorded run. The tactic checks the common units, scale, adjacent credit and endpoint arithmetic. It does not infer a heap invariant or price the enclosing loop. No implementation was copied or private adapter added.

## Raw controls

| Change in scratch | First relevant diagnostic |
| --- | --- |
| Pair `costs i hi` with the genuine `localBound (i + 1) later` | Application type mismatch in `transfer_step_le`. The first units depend on `cmd i` and `s i`, the second on `cmd (i + 1)` and `s (i + 1)`. |
| Prove a weaker measured family with one extra unit at each i | The original local inequality did not match the padded units in `transfer_step_le`. |
| Present the consequence `units (cmd i) (s i) ≤ charge (cmd i) + 5 * height (s i)` | `expected units plus outgoing potential`. An untyped `Nat.le_trans` consequence on the earlier build gave `expected a local potential inequality`. |
| Prove the truncated difference `units + after - before ≤ charge` by `omega` | Application type mismatch in `sub_le_iff_le_add.mp difference`. Natural subtraction does not provide the additive group instance. |
| Replace all outgoing credit with zero while retaining the previous incoming credit | `the outgoing credit does not match the next incoming credit`, comparing `↑2 * 0` to the scaled height at `i.succ`. |
| Omit `m * 5`, omit the scaled `m * 2`, drop either endpoint credit or use the final height at `m + 1` | Each gave `the requested endpoints or charges differ from the transferred inequality`. The emitted total kept both allowances and both boundary heights. |
| Ask for `m + 1` operations with `Nat.le_refl (m + 1)` | `the prefix bound must refer to the recorded length m`. |
| Use the whole measured history for the target at k without `through hk` | The two endpoints differ. The transferred inequality still referred to m. |

## Product and publication checks

For two consecutive commands, the measured inequalities combine into `steps i + steps (i + 1) ≤ 2 * (units₀ + units₁ + 9)`. This is the same allowance of eighteen steps with no trailing summand. The two local inequalities cancel the intervening credit. The new product rule transferred that cost directly. A second private check grouped the first `2 * p ≤ m` commands into a family indexed by i with starts `2 * i`. It retained the exact measured sums of both steps in each pair, `18 * p` fixed steps, both command charges, and the credits at `s 0` and `s (2 * p)`. The trace checked adjacency before both arithmetic endpoints. The original public bound keeps the two allowances separate.

The final Windows chapter copy passed with the original `body_steps` signature re-applied verbatim, the guarded controls and the additional private positive checks. The checker ran under the exclusive slot 2 lock in the pinned WSL workspace using `LEAN_NUM_THREADS=1 lake env lean -j2`. Only private scratch enabled the requested `trace.Complexity.amortized`. No limits changed. Raw failures above were checked without guards and none used a timeout. The final positive run exited successfully without warnings. `#print axioms` reported only `propext`, `Classical.choice` and `Quot.sound` for `body_bounds`, `body_step`, `body_steps`, `body_prefix`, `Finset.transfer_step_mul_le` and both private product proofs.

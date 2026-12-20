# R36 boundary case

Frozen before replay. Use the existing single-cell call contract, an observed
reader subtype and a named conjunction of separation and bounds. Preserve both
postconditions, the actual heaps and every binder of `observe`. No runtime code.
The only local definition is the two-line `Ready` conjunction.

```lean
  exact ⟨update.contents, (update.contents_of_disjoint ready.1 reader.property).read ready.2⟩
```

One proof line, four manual field uses, no hint list, projection commands or
adapter. The dependent result type separately uses `ready.2` once. Planned replay
selects `[update, reader, ready]` and fills the same constructor and two theorem
applications by assumption. Keep the first replay even on failure.

Check a missing premise under an implication, plain Nat input, a sibling goal
and a proof hole. Distinguish rejection at selection from a failing body.

Original controls before replay. Keep the missing premise
independent of the sibling check. Use a body that always succeeds for invalid
inputs so rejection must come from selection.

```lean
example {P Q : Prop} (conditional : P → Q) (n : Nat) : Q → Q := by
  fail_if_success with_observations [n] => skip
  fail_if_success with_observations [(show Q from ?_)] => skip
  intro h
  exact h

example {P Q : Prop} (conditional : P → Q) : P → Q := by
  suffices Q ∨ (P → Q) from fun p => this.elim id (· p)
  fail_if_success with_observations [conditional] => (left; assumption)
  exact Or.inr conditional

example {P Q : Prop} (pair : P ∧ Q) : Q ∧ Q := by
  constructor
  · with_observations [pair] => assumption
  · fail_if_success assumption
    exact pair.2
```

## Baseline check

First Lean run passed without diagnostics in the assigned WSL cache under
the shared lock (`lean -j2 -R docs`, focused import only). A separate locked
`lean -j2 --stdin` importing the resulting module reported
`[propext, Classical.choice, Quot.sound]` for `observe`. No remaining goals.
Before Lean ran, sandbox WSL access failed with `Wsl/E_ACCESSDENIED` and
the first escalated rsync failed with code 11 (literal quotes in the target).
Using the supplied shell quoting fixed the path. No Lean edits or retries.

The author supplies the actual effect, reader contents, separation and index
bound. This case tests evidence reuse only. It establishes no new call cost.

## Frozen driver36a replay

Copied the frozen .lake cache into the assigned scratch. Added only the
Observations import for the tactic. First replay passed without tuning.

```lean
  with_observations [update, reader, ready] =>
    refine ⟨?_, (update.contents_of_disjoint ?_ ?_).read ?_⟩ <;> assumption
```

| observe body | Lines | Hint expressions | Field uses | Projection commands | Private adapters | Residual goals |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Direct | 1 | 0 | 4 | 0 | 0 | 0 |
| Selected | 2 | 3 | 0 | 0 | 0 | 0 |

Both use the same two public lemmas and one constructor. The four holes are
solved by assumption. The unchanged result still projects reader.val and
ready.2, and the Ready definition is unchanged. No new helper code.
Controls separately use four hint expressions and one explicit pair.2.
First run had these diagnostics (no proof failures).

```text
docs/ComplexityDocs/Verification/SelectedEvidence.lean:37:22: warning: unused variable `conditional`

Note: This linter can be disabled with `set_option linter.unusedVariables false`
docs/ComplexityDocs/Verification/SelectedEvidence.lean:37:44: warning: unused variable `n`

Note: This linter can be disabled with `set_option linter.unusedVariables false`
docs/ComplexityDocs/Verification/SelectedEvidence.lean:38:43: warning: this tactic is never executed

Note: This linter can be disabled with `set_option linter.unreachableTactic false`
docs/ComplexityDocs/Verification/SelectedEvidence.lean:39:58: warning: this tactic is never executed

Note: This linter can be disabled with `set_option linter.unreachableTactic false`
```

First unguarded check via locked stdin (exit 1). Split the invalid selections
so both are reached. The last two failures are in assumption, showing selection
succeeded but supplied neither conclusion.

```lean
import ComplexityDocs.Verification.SelectedEvidence
example {P Q : Prop} (conditional : P → Q) (n : Nat) : Q → Q := by
  with_observations [n] => skip
  intro h
  exact h
example {P Q : Prop} (conditional : P → Q) (n : Nat) : Q → Q := by
  with_observations [(show Q from ?_)] => skip
  intro h
  exact h
example {P Q : Prop} (conditional : P → Q) : P → Q := by
  suffices Q ∨ (P → Q) from fun p => this.elim id (· p)
  with_observations [conditional] => (left; assumption)
  exact Or.inr conditional
example {P Q : Prop} (pair : P ∧ Q) : Q ∧ Q := by
  constructor
  · with_observations [pair] => assumption
  · assumption
    exact pair.2
```

```text
<stdin>:3:21: error: expected a proof or a record with immediate proof fields
<stdin>:7:21: error: observation has unresolved holes
<stdin>:12:44: error: Tactic `assumption` failed

case h
P Q : Prop
conditional observation✝ : P → Q
⊢ Q
<stdin>:17:4: error: Tactic `assumption` failed

case right
P Q : Prop
pair : P ∧ Q
⊢ Q
```

Final guide added explanations, prefixed the first control's unused binders
with underscores and scoped the unreachable-tactic linter exception to its
deliberately unreachable skip bodies. Locked Lean passed cleanly. Separate
axiom checks after first and final replay gave the same three as baseline.
Only this guide was compiled. Direct projection is shorter here. Try a larger
tactic that consumes several of the same observations across repeated goals
before recommending selection as a default.

# R79 paired evidence at a preloaded launch

## Decision

One covered launch theorem for `FunctionWorkDepth` is useful. The gap is a
conditional resource domain or input-dependent pair in a program where only
the reachable table preserves ranges. Splitting a pair into two projections
on its own does not justify another whole-table theorem. Both approaches
below were checked in private scratch before the interface decision.

## Existing paths

* `FunctionLaunch.execute_le_within_of_rangePreserving` in
  `Realization/Launch` takes the source total contract, all body ranges,
  depth, cost and source input. The optional `nested` and `priced` proofs
  concern only the launched arguments and heap. For a pair, `priced`
  already reuses the depth input. Its `capacity` can compare the actual
  depth bound to a larger launch allowance. The theorem derives word
  positivity, argument fit and heap fit from the launch.
* `FunctionLaunch.execute_le_within` in `FunctionContract` accepts a
  separate `FunctionRealizable` at the launch depth, with `ready` and
  `priced` implications. This remains the right path for dynamic range
  arguments outside a static cover. At the lower level
  `FunctionRealizable.execute_le_within` accepts the three concrete
  input proofs directly. It identifies the body duration by equality
  of the actual lowered body time, charges the outer invocation and
  halt, and retains the same outcome and invocation.
* `FunctionBudget.execute_covered_within` already accepts a launch,
  total contract, input, `RangeClosedAt` and capacity. Its defaults try
  `ram_source_ranges_at` and reflexivity. It relies on a fixed price
  and nesting on `True`. `execute_within` specializes it via
  `RangeClosedAt.of_all`. A `FunctionBudgetOn` instead exposes a pair on
  its own domain via `.property`. Dropping this domain to construct a
  uniform budget would lose a necessary hypothesis.

## Splay on the existing interface

The scratch replay of `Sequence.splay_execute_within` kept its exact
statement, including common capacity `nodes / 2`. Both
`pair.depth` and `pair.cost` came from `splay_workDepth_at`. This
argument worked with the existing range-preserving launch.

```lean
(nested := by intro _; with_observations [input] => ram_call_input)
```

Root and query match definitionally. `with_observations` exposes
`Input.represented` from the stronger source input. The existing
`⟨rfl, rfl, input.represented⟩` is already direct. Uniqueness and the
three disjointness facts remain required by source correctness. The
structural inequality `splayDepthBound_le_numNodes`, the size equality,
argument fit from the represented root and buffer and query ranges, and
the final `splayInvocationBound_le` are application facts.

`Compiled.splay_execute` uses the projection that drops `Within` at
the exact depth. The sequence needs `Within` at the original, potentially
larger allowance. `Complete.run_with_space` carries that evidence through
`CallSeries.AdvancesWith` and `exists_history_with`. The next entry uses
the actual halted state via `Source.State.ofRam`. The result's heap
representation, preservation, size and inorder facts support the next
input. `FunctionExecution.Within.measured` identifies the same body
duration. `heapAccesses_below` and `heapAccesses_card_le` concern physical
addresses of that run. The series uses a union, so reusing an address
does not add a second word. No smaller launch and subsequent capacity
conversion is needed.

## Checked general direction

The scratch theorem took `launch spec pair input resource capacity cover`.
For arguments `args` and heap `initial`, the last four premises were
`pre args initial`, `resources args initial`, `levels args initial ≤ depth`
and `RangeClosedAt w program fn`. Both prices were arbitrary functions
of the actual arguments and heap. The conclusion was one
`FunctionExecution` with the original postcondition, steps bounded by
`callSteps (programControl program) (lowerFunc program fn) (work args initial) + 1`,
and `out.Within depth`. The proof used the existing launch machinery.

```lean
have feasible : FunctionRealizable program w depth fn
    (fun xs h => pre xs h ∧ resources xs h ∧ levels xs h ≤ depth ∧ EnvFits w xs ∧ HeapFits w h) := by
  intro xs h ⟨legal, priced, fits, locals, cells⟩
  obtain ⟨finish, value, exec, _⟩ := spec xs h legal
  obtain ⟨_, realized, _⟩ := cover.realize launch.positive locals cells exec
  exact ⟨finish, value, (pair.depth xs h priced realized).mono_depth fits⟩
exact feasible.execute_le_within spec pair.cost launch
  ⟨input, resource, capacity, launch.arguments, launch.memory.heapFits⟩ input resource
```

This local feasibility predicate keeps the capacity comparison specific
to the launch. No universal implication from source input to resource
input is required. A second full Splay replay passed with this proof,
the same projected resource input, the original depth inequality and
`.of_all (program_rangePreserving w)`.

## Independent restricted table

In `Examples.Language.MixedTable`, `not_all_ranges w` excludes the
whole-table path because of the unrelated successor. The ordinary
uniform `queryBudget` has nesting two. For the real disabled path,
`ram_source_bounds_intro`, substitution of `enabled = false` and
`ram_source_bounds` proved work `4 + 2 + 2` and internal depth zero on
`Ops.query_onArgs fun _ _ _ enabled _ => enabled = false`. This predicate
alone cannot prove the source contract. The launch used `query_total a`
with actual contents and the vacuous disabled index implication. The
restricted cover came from `ram_source_ranges_at`.

For arbitrary launch depth the resulting single outcome returned the cap,
met the full invocation charge, retained `Within depth` and satisfied
`out.heapAccesses.card ≤ heapLimit + (depth + 1) * ABI.frameSize (programControl Ops.program)`
via `within.heapAccesses_card_le`. A launch with allowance one could use
the conditional proof. The uniform nesting two could not fit that
allowance. This client motivates sharing the covered feasibility proof.

## Verification and boundary

Private WSL slot 2 used the public pinned path and unchanged proof settings.
`Shared.lean`, `Restricted.lean` and `Controls.lean` passed. The two Splay
replays, generic launch, disabled bound and actual query launch reported
only `propext`, `Classical.choice` and `Quot.sound` under `#print axioms`.
Guarded failures tested a missing explicit Splay depth comparison, missing
supplied cover by assumption, the too-small allowance and a certificate
for `cappedId` at `queryId`. The latter rejected the term before a later
inline proof ran, producing an unreachable-tactic warning. A separate
`by decide` proved that the uniform nesting does not fit one. Missing
evidence checks test elaboration, not impossibility of proving the
missing facts by other means.

For a public implementation, reuse the covered direction for uniform
budgets if dependencies permit. Existing input projection, exact-depth
defaults and range automation are adequate starting points. Keep
`FunctionLaunch` itself, static coverage or independent dynamic readiness,
and any mathematical capacity inequality explicit. No new result record,
second runner, global resource implication or proof of safety from the
final value is needed.

## Public implementation after the decision

The theorem is in `Complexity.Computability.Ram.Compiler.Language.FunctionBudget`
with its existing imports. The checked application order is

```lean
pair.execute_covered_within launch specification input resourceInput cover capacity
```

`resourceInput` defaults to a matching local hypothesis or `True.intro`.
This is a call-site tactic. Pass the proof explicitly for an inline
construction absent from the context, or when the resource predicate
requires a projection. The cover defaults to `ram_source_ranges_at` and
capacity to `Nat.le_refl _`. The comparison uses `levels args initial`
at this launch only. The theorem evaluates `work args initial` under
the full invocation charge and retains `outcome.Within depth`.
`FunctionBudget.execute_covered_within` now applies this theorem to
`budget.property` with `trivial`, forwarding its original cover and
capacity. Its signature and the other uniform APIs are unchanged.

The final Splay application in scratch was

```lean
pair.execute_covered_within launch (splay_total key query tree) ⟨rfl, rfl, input⟩
  (resourceInput := by with_observations [input] => ram_call_input)
  (cover := .of_all (program_rangePreserving w)) (capacity := depthBound)
```

The implementation compiled in private WSL slot 2 against the pinned
library. A private import overlay used that object for the consumer
checks. The original Splay statement passed. The disabled mixed-table
client passed with an inferred cover and explicit capacity, retaining
the physical address bound. The enabled client used both
`queryBudget.property.execute_covered_within` and the original
`queryBudget.execute_covered_within` at depth two with defaults.
A generic same-domain proof verified local input reuse. A launch at
depth one rejected the two-level default, an omitted conditional
resource proof and the wrong callee. The disabled pair at the same
launch passed with explicit resource input and capacity.

`#check @FunctionWorkDepth.execute_covered_within` confirmed the argument
order. The new theorem, both uniform within routes, Splay replay, mixed
table proofs and same-domain proof reported only `propext`,
`Classical.choice` and `Quot.sound` under `#print axioms`. No settings,
example edits or shared builds were needed.

## Checked guide

`docs/ComplexityDocs/Verification/PairedLaunch.lean` imports the existing
`MixedTable` program. In `ComplexityDocs.Verification.PairedLaunch`,
`disabled` proves only the conditional resource claim. `disabledRun`
uses independent `query_total` evidence and the actual launch. The
author provides contents, the false flag and `Nat.zero_le depth`. The
entry cover is inferred. The result retains the cap, invocation bound,
original `Within depth` and address bound for one outcome. The guide
spells out the preloaded boundary and the role of the outer frame.

At allowance one the uniform query bound and a helper certificate for
a different index were rejected. The disabled pair succeeded on that
same launch. An enabled input with a legal index could not use the
disabled pair. The original uniform route succeeded at allowance two.

The guide passed without warnings in private WSL slot 2 against the
previously checked private `FunctionBudget` object and pinned dependencies.
The Windows file matched the scratch source after removing the two
appended axiom queries. Both named proofs reported only `propext`,
`Classical.choice` and `Quot.sound`. This guide step changed no library
files or registrations and ran no shared build.

After publication of `r79-pair`, a fresh slot 2 copy of the Windows
chapter passed using only the public pinned path, without the private
overlay. All controls passed without warnings. The source prefix matched
Windows and both axiom checks returned the same three dependencies.

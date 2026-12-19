# R34 independent client

## Design and freeze

I own the client and comparison. The driver and observation rules are independent.
I selected a masked lookup from the typed frontend declarations. Its Bool view
controls a branch that reads a Nat view paired with a fallback. The index is a
separate word. This tests evidence reuse and call entry (the 25% heap, 25%
reuse and 20% call priorities). The other reference weights are 15% control
flow, 10% resource bounds and 5% diagnostics. These are planning weights only.

Before loading driver34a I checked and froze the program, generated arguments,
all binders, conclusions and controls in `Examples/Language/LaunchInputs.lean`.
Use the same entry state, placement and actual heap for every replay of a claim.
The second claim gets the mask at entry and the data at a prior heap. Growth
permits transporting its root, without preserving data contents. The third
claim exercises the entire launch with this change.

## Public baseline

The locked direct WSL Lean check passed. Count nonblank tactic lines after
`by`, excluding statements, diagnostics and axiom queries. No private adapters.

* `launch` takes two lines. Constructor plus `simp_all` consumes capacity,
  arena and word inequalities automatically. Supply the generated tuple name,
  two size projections and two validity-to-root paths. Targeted `simp` with
  reversed size equations and local facts also passed in three lines.
* The checked five-line alternative is retained here for comparison.

```lean
  refine ⟨cap, ?_, ?_, arena⟩
  · have := mask.size_eq
    have := source.size_eq
    ram_arguments
  · simp [Masked.lookup_args, mask.valid.rooted, source.valid.rooted]
```

* `rootsAfterGrowth` takes one line with the tuple name and two root paths,
  one explicitly transported. The full changed-heap positive control in
  `checkPremises` uses two tactics over three lines with the same transport.
* Removing capacity or arena prevents the full simplification proof. At the
  components, removing the fallback range blocks `ram_arguments`, and removing
  growth blocks rooting the prior view. Target guards verify the exact fields
  before closing them. The three axiom queries report only `propext`,
  `Classical.choice` and `Quot.sound`.

## Frozen driver34a replay

After the baseline passed, I copied the supplied driver cache into the assigned
private WSL scratch and imported
`Complexity.Computability.Ram.Compiler.Language.Arena.LaunchInputs`.
The first replay used only `arena_launch` on each unchanged statement.
Lean exited 1. Both full launches had exactly these residuals, in this order.

```text
arguments.fits.fits.fitsValue.left    ⊢ values.length < 2 ^ w
arguments.fitsValue                   ⊢ flags.length < 2 ^ w
```

The standalone changed-heap root proof passed immediately. The driver also
discharged both launches' root fields, scalar fits, capacity and arena.
There was no remaining heap obligation with growth present. Neither validity
nor the supplied mathematical size inequalities alone rewrite descriptor lengths.

The checked A version of `launchReplay` used one tactic line with two explicit size projections
in a trailing `simp_all`. Compared with the strongest baseline it saves the
tuple name and two root paths. `rootsAfterGrowthReplay` stays at one line
and drops the tuple name, both root paths and explicit transport application.
`checkPremisesReplay` deliberately exposed the two size equations before
testing omissions. This form takes three proof lines excluding controls,
equal to the wrapped changed-heap baseline. Both versions use zero
private proof adapters, zero shared client helpers and no extra premises.

For each omission, a failed completion check is paired with a double
`fail_if_success` sandbox. The latter requires the diagnostic script to
succeed and rolls it back. It checks the target and exactly one goal, so a
tactic error by itself cannot pass. With all inputs restored the launch closes.

| Removed | Sole residual |
| --- | --- |
| `cap` | `FunctionCapacity Masked.program Masked.lookupId w depth limit` |
| `arena` | `ArenaRep placement cursor limit heap entry` |
| `hf` | `fallback < 2 ^ w` |
| `growth` | `values.Rooted heap` |

The final direct `lean -j2` run under the assigned lock exited 0. All six
`#print axioms` checks reported the same three standard axioms. No aggregate
build was run. The author still supplies machine capacity, actual arena,
observations, four word bounds and any needed heap relation. Launch alone
gives neither read safety nor a result or cost theorem. A useful next step
would be to project `Contents.size_eq` for matching descriptor length goals
and retry word arithmetic. A prior size equation concerns the same descriptor
and cannot authorize a read or replace the current root.

## Frozen driver34b first replay

I synced the frozen B cache into the same private scratch. The first run
removed A's trailing `<;> simp_all [mask.size_eq, source.size_eq]` and the
two `have` lines in the changed-heap replay. No tag hints were present.
I verified the original baseline, program, statements and diagnostic scripts
were unchanged. The public example keeps this first B version.

| Positive proof | Baseline lines | Completed A lines | First B lines | Explicit size projections A → B |
| --- | ---: | ---: | ---: | ---: |
| Same-heap launch | 2 | 1 | 1 | 2 → 0 |
| Root after growth | 1 | 1 | 1 | 0 → 0 |
| Changed-heap launch | 3 | 3 | 1 | 2 → 0 |

All three positive proofs closed with `arena_launch` alone, with zero
private adapters or shared client helpers. A's two length goals per launch
disappeared because B projects the observed size equations and can use
`hb` and `hd`. The prior observation still describes the length of the
same descriptor. It says nothing about current contents. Each of the four
unchanged omission checks left exactly the single goal in the A table,
including the current root when growth was absent.

The first locked WSL `lean -j2` run exited 0. All six axiom queries again
reported only `propext`, `Classical.choice` and `Quot.sound`. No aggregate
build was run. The author still supplies all four inequalities, both
observations, capacity, arena and the required growth relation. The Bool
buffer contributes a length, with no scalar Bool or option tag in this
signature. This replay therefore does not exercise B's tag-width arithmetic.
Read bounds, contents preservation, execution and cost remain separate.

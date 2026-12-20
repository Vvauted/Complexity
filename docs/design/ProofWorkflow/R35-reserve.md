# R35 capacity calculation

## Design

The capacity author owns the natural-number algebra. Admission and execution
remain separate proofs. Use a right fold in request order, with a peak relative
to the entry measure. Split the peak test at a stage boundary and transport
only the retained growth to the suffix. Check concatenation, additive growth,
released scratch, uniform bounds and a schedule whose final growth fits while
its intermediate demand exceeds capacity.

## Implementation and author effort

`Complexity.Analysis.Reservation` imports only Lean's `Init`. It combines
`Nat.add_max_add_left`, `Nat.max_le` and the standard list operations. In
`Complexity.Reservation`, `empty` is a two-sided identity for associative
`thenDo`. The test `thenDo_peak_le_iff` splits at an arbitrary initial
measure, preserving the offset for the second stage.

| Author task | Hand calculation without these rules | Shared result |
| --- | --- | --- |
| Join batches | Induct over the first list and reassociate maxima | `summarize_append` |
| Account for retained growth | Sum the shifts through the suffixes | `summarize_retained` |
| Keep everything | Show the second term dominates at every maximum | `summarize_keep`, `summarize_keep_eq` |
| Release everything | Carry a zero shift and prove a maximum bound by induction | `summarize_scratch`, `summarize_scratch_eq`, `summarize_scratch_peak_le_iff` |
| Use conservative per-request peaks | Sum peaks or multiply a common bound by length | `summarize_peak_le_sum`, `summarize_peak_le_length_mul` |
| Mix growth with temporary use | Prove one shared allowance suffices across suffixes | `summarize_peak_le_retained_add` |

This comparison concerns the mathematical obligations only. No client files
were inspected. The mixed probe below uses no private adapter or client list
induction. The author still supplies the local inequality for the chosen
reservation and compares the resulting expression against available capacity.

## Verification

The pinned WSL scratch compiled the module directly under the shared lock
with `lean -j2`. Separate stdin probes checked the following cases with
`import Complexity.Analysis.Reservation` and `open Complexity Reservation`.

```lean
example : (summarize id [keep 3, scratch 5]).retained ≤ 5 ∧
    ¬ (summarize id [keep 3, scratch 5]).peak ≤ 5 := by decide
example : (summarize id [scratch 5, keep 3]).peak = 5 := by decide
example : (summarize scratch [5, 3]).peak ≠ 8 := by decide
example : ¬ (summarize keep [5, 3]).peak ≤ 5 := by decide

example (xs : List Nat) :
    (summarize (fun x => (keep x).thenDo (scratch 3)) xs).peak ≤ xs.sum + 3 := by
  apply Nat.le_trans (summarize_peak_le_retained_add _ (extra := 3) (xs := xs) ?_)
  · simp [summarize_retained, keep, thenDo, scratch]
  · intro x _
    simp [keep, thenDo, scratch]
```

Both orderings retain three units. Keeping three first requires eight at
the second stage. Releasing five first lets the entire schedule fit in five.
Summing scratch requests gives a safe overestimate. Treating retained
requests as scratch can admit an insufficient capacity.

The initial `Type*` syntax required a broader import, so the module uses
`Type _`. A probe using `rw [summarize_keep id]` on `summarize keep xs`
failed to match the lambda. The two direct `_eq` forms fixed this for
natural lists. The final probes passed, including a pointwise scratch bound.
Separate `#print axioms` checks on composition, list and envelope theorems
reported only `propext` and, for some proofs, `Quot.sound`.

## Boundaries and next check

These are sufficient bounds on additional capacity. The author must justify
retention, release, local admissibility, invariant preservation and actual
growth for the operations in question. Execution evidence is still needed
for any physical footprint claim. The calculation does not subtract space
freed from an earlier batch. Next check a pair of independently summarized
batches against a state-dependent admission rule, including a nonzero start.
The round's 25/25/20/15/10/5 planning reference is unchanged. This assignment
focuses on the reusable resource calculation shared by admission proofs.

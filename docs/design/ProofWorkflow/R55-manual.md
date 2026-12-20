# R55. Inferring a clipping budget on ordered intervals

## Design and scope

The existing `Examples.Language.ClipProgram` calls one imported selector
twice with opposite flags. It exercises contract order, a returned value
and the optional table embedding without a new algorithm. Fix the lower
endpoint `lo` before opening the caller's arguments. Require the supplied
lower endpoint to equal it and the upper endpoint to be at least as large.
These hypotheses support the guarantee that clipping retains the lower
bound. The underlying program also terminates on reversed intervals.

This chapter covers contract composition and fact reuse in the
25/25/20/15/10/5 reference mix. The coordinator owns the inference API.
The recursive and mutable applications are independent checks.

## What the author supplies

* `selector` pairs the two existing uniform proofs from `choiceBudget`
  in a single constructor. This is an explicit private adapter from
  `FunctionBudget` to `FunctionWorkDepth`.
* `raiseLower` and `cap` specialize `Ops.choose_total` using `choose_eq`.
  The first supplies a lower bound on the actual return. The second
  requires that bound on both arguments of the minimum. These source
  proofs use the mathematical maximum and minimum inequalities.
* `clip` supplies the domain, both pairs in order and one embedding.
  No slot, local environment, intermediate heap, continuation price,
  initialization charge or stack maximum is written by the caller.
  The term checks both inputs and prices the same realized returns.
  The author still supplies source contracts. Caller totality, word
  safety, realizability and launch capacity remain separate.
* `uniform` independently checks the original all-input syntax using the
  renamed selector budget. It serves only as the comparison. No other
  private helpers were added.

## Validation and diagnostics

The complete chapter passed in isolated WSL scratch at
`agents/r55-manual` using the public pinned Lean path, `LEAN_NUM_THREADS=1`
and `flock "$HOME/.complexity-loop-second.lock" lean -j2`. The property
type checked on the declared domain. Work agreed with the old form by
reflexivity and internal depth reduced to two. Scratch `#print axioms`
on `selector`, `raiseLower`, `cap`, `clip` and `uniform` reported only
`[propext, Classical.choice, Quot.sound]`.

Both guarded failures passed. Replacing each final `#check_failure` with
`#check` and removing the corresponding `#guard_msgs` in scratch exposed
the expected second-call obligation `lo ≤ value ∧ lo ≤ high`. One case
drops endpoint order. The other gives the original model equation without
the first selector's lower-bound lemma. Both diagnostics show a
`Nat.le_refl` type mismatch against the remaining conjunction. Reporting
the unresolved input directly could improve the diagnostic. No workaround
or library change was needed.

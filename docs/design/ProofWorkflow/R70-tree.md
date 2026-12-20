# R70. Name both bounds at the rotation certificate

## Scope and ordinary Lean

The application probe uses the complete `SplayWorkDepth.lean` proof
in private WSL scratch. It retains the original induction, progress
proofs, layer arithmetic, domain, formulas, imports and local limits.
Only the candidate terms and projection cleanup change. The public
budget API and its integration belong to the coordinator.

An inline type ascription works for both helpers. For example the
first element of the existing `+local using` list can be written as

```lean
(show FunctionWorkDepth Implementation.program Implementation.rotateRightId
  (fun _ _ => True) (fun _ _ => rotationBodyBound) (fun _ _ => 0)
  from rotateRightBudget.property)
```

Using the corresponding left term in the same list closed the full
proof with just `simp [splayDepthBound, Tree.height]` on the paired
step. No projection equality hypotheses were needed. This ordinary
option repeats the program, slot, domain and two constant functions
at each helper. It shows that the caller can retain the existing
structural arithmetic once the certificate has the intended type.

## Checked prototype

The scratch-only theorem `Ram.LanguageCompiler.FunctionBudget.scratchNamed`
takes a uniform budget, `work depth : Nat`, then
`price_eq : budget.price.val = work` and
`depth_eq : budget.nesting.val = depth`, each defaulting to `by rfl`.
Its result is `FunctionWorkDepth` on the budget's actual program and
slot with domain `True` and the two requested constant functions.
The proof substitutes the two names and uses `exact budget.property`.
There is no body traversal, reassembly of projections or rotation rule
in this theorem.

The following was the entire paired step in the second full check.

```lean
    ram_source_bounds +local using [
      rotateRightBudget.scratchNamed rotationBodyBound 0,
      rotateLeftBudget.scratchNamed rotationBodyBound 0]
      simp [splayDepthBound, Tree.height]
```

Both default equalities elaborated directly in the candidate list.
The four caller equalities and their simp hints were absent. No budget
unfolding, recursor expansion tactic or additional theorem per call
was required. The projected price and depth still come from the
independently inferred bounds. A theorem suffices for this application.

## Controls and validation

The left certificate failed at the right slot despite identical prices.
The right certificate rejected `rotationBodyBound - 2` and separately
rejected depth one. The latter is a larger allowance than zero and
checks that naming requires equality even when weakening could work.
For arbitrary symbolic work and depth, the defaults failed, as did
supplying only the work equality. Providing both checked equalities
succeeded. The rotations have no internal calls, so these controls
cannot test dropping a level of a nested helper.

Both complete modules passed without Lean warnings in sequential
isolated WSL slot 2 checks using the pinned public path,
`LEAN_NUM_THREADS=1` and `lean -j2 SplayWorkDepth.lean`. Scratch
`#print axioms` for `splay_workDepth_at`, `splay_costBound_at` and
`splay_depthBound_at` in both checks and for the shadow prototype
reported only `propext`, `Classical.choice` and `Quot.sound`.
The prototype stage made no public Lean edits.

## Public theorem

After approval, `FunctionBudget.named` was added beside `property`
in `FunctionBudget.lean`. Its only proof steps substitute the requested
work and depth using the supplied equalities and return `budget.property`.
The documentation states the uniform input domain, points to
`FunctionWorkDepth.mono_bound` for larger allowances and keeps source
totality separate.

The complete edited module passed without warnings under the private
WSL slot 2 lock with the same pinned path and settings. Scratch
`#check` confirmed the two default `by rfl` arguments, unchanged program
and function, and the constant work and depth on `True`. Scratch
`#print axioms Ram.LanguageCompiler.FunctionBudget.named` reported
only `propext`, `Classical.choice` and `Quot.sound`. The coordinator
owns the public build. The caller still awaits migration clearance.

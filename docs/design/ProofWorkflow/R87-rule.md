# R87 pointwise source success

## Public rule

Import `Complexity.Language.Eval.Pointwise`. It imports only
`Complexity.Language.Eval.Verification`. With all data implicit,
`Complexity.Language.FunctionTotal.of_eval_at success` takes

```lean
success : program.eval fn args heap = Part.some (.ok value, finish)
```

and produces

```lean
FunctionTotal program fn (fun actual initial => actual = args ∧ initial = heap)
  (fun _ _ result final => result = value ∧ final = finish)
```

The proof specializes `FunctionTotal.iff_eval.mpr` by matching both entry
equalities. A successful equation is required. There is no heap frame,
word, resource or compiler premise. The caller must prove that the entry
is the one named by the equation.

## Prior interfaces and reduction

The public library has `FunctionTotal.eval_spec` for the forward direction,
`iff_eval` for general domains, `cast_iff_eval` for transported signatures,
and `of_eval_eq_pure` for uniform pure correspondence. I found no public
singleton rule. The example-local `Complexity.Language.Examples.SegmentBeats.exactCall`
in `Examples/Language/SegmentBeats/Machine/Source.lean` duplicates this
specialization. That file is outside this assignment.

The generated observation in `Syntax/Core/Function.lean` binds the typed
arguments and builds an environment for `Program.eval`. In scratch,
`whnfUntil lhs` targeting `Program.eval` stopped at the five arguments
`signatures, program, fn, args, heap`. The writer had no result cast and
`have spec := FunctionTotal.of_eval_at success` inferred its whole type
without an expected contract. The diagnostic that only logged the head
gave an unused-tactic warning. No identifier parsing or evaluation of
the algorithm was required.

## Applications and boundaries

A scratch generated writer updates a cell and returns its index. A read
at that returned index uses the new heap. From a successful store I
proved both named equations using the generated evaluation rules and
`Heap.read_write`. The identical `FunctionTotal.of_eval_at` applications
served as the two specifications in both `source_path calls` and an
ordered `function_budget%` with separately inferred helper budgets.
The caller returns the payload on the actual updated heap. Neither the
library rule nor the source proof uses the resource bounds.

An abstract `SignatureMap.eval` carries a cast of the whole action.
With a generic signature equality, the head probe and direct application
both failed. Rewriting by `emb.eval_eq` exposed the original evaluation
and the same rule succeeded. For transport to the linked table reuse
`FunctionTotal.renameCalls` on the source contract. The observation of
a named writer did not require such a cast.

Private refusal checks rejected a finite fault, `Part.none`, a different
index, an independent initial heap, another program over the same table,
and a postcondition replacing the final heap by the initial heap.
The other program variable, used only in a refusal, drew an unused-variable
warning. The isolated module and application checks passed with the
pinned path, slot 1 exclusive lock, `LEAN_NUM_THREADS=1` and `lean -j2`.
Scratch `#print axioms` reported only `propext`, `Classical.choice` and
`Quot.sound` for the rule, source caller, budget and refusal proof.

The coordinator confirmed the pinned `r87-rule` build. An optional
low-level `mkAppM` experiment initially used a hygienic quoted identifier
that did not resolve the scratch hypothesis. The corrected probe was
cancelled while queued for the shared lock at handoff. No result is
claimed for that experiment or its opaque-result case. The ordinary
inferred application and head check above passed independently.

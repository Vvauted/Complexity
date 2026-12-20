# R91 · Where a uniform allowance must be justified

Source review only. No elaboration or diagnostic run. The two scope boundaries below follow from the rule types.

## Three imported updates

In `Examples/Language/AlternatingBudget.lean`, `adjustBudget` uses the imported `boundedMap_total_frame` and `boundedMap_workDepth` families. The passes need snapshots `a`, `b`, then `updated p a` on their respective heaps. The second frame carries the first update across the right-hand write. `adjustBounds` already shows the work before rewriting.

```lean
passPrice a.size + (passPrice b.size +
  (passPrice (updated p a).size + (2 * fieldCount (.buffer .nat) + 2))) + 2
```

Today `ready` equates the first cap with external `p`. In the proposed variant the first cap is an entry projection. The last snapshot still depends on that projection, even though unfolding `updated` and applying `Array.size_map` removes it from the numeric operand. The cap is available before **every** call. Provided the returned heaps themselves have disappeared from the prices, the final body comparison suffices here. Expect `price a.size b.size + 2` and depth `2`. Retain the real cap in the final contents and keep both frame transfers.

## Creation and assignment are separate

* Both macros in `CallBudget` and `LocalCalls` create the two `FunctionBudgetOn` holes outside `ram_source_calls_intro`. The `FunctionWorkDepth.of_stmt` conclusion adds two to body work and preserves depth. Both drivers apply `StmtWorkDepth.mono` inside the opened entry. The raw body prices can see that entry. The final `budget` and `capacity` reflexivity steps unify the inferred operands with the outer allowances. `BoundArithmetic.close` requires a determined comparison, so calling `ram_bound` on an unknown allowance cannot perform this assignment.
* `CallInputs.applyPair` applies `StmtWorkDepth.call_of_spec` or `call_seq_uniform` **before** `openPost`. Write `w,d` for the selected functions applied to `args.eval entry.locals` and `entry.heap`. The conclusion fixes the current shape to `callCost program fn w + nextWork` and `max (d + 1) nextBound`. The discarded-result sequence adds another `2` before `nextWork`. Both suffix prices are single naturals scoped before the universally quantified result, heap and postcondition.
* `SourceContract.enter` can substitute direct post equations. If a fresh value survives, the next rule may already need to assign the earlier suffix hole to an expression containing it. For example, a later work operand of shape `(updated value a).size` requires propositional rewriting. The first blocked obligation is matching the later call conclusion against `StmtWorkDepth … nextWork nextBound` in that continuation. The same issue applies to depth and to a fresh heap. There may be no final arithmetic goal to rewrite. This is a predicted failure site, distinct from the entry-cap case.

## Recommended opt-in implementation

1. Keep selection, embedding, prefix execution and the two independent premises `resourceInput` and `input` unchanged. Keep the current unannotated path and its exact price spelling. Candidate-level `FunctionWorkDepth.mono_bound` works when both comparisons hold pointwise throughout the resource domain. It can miss rewrites exposed only by evaluating the actual arguments or using a local post fact. Avoid making selection solve another universally quantified contract.
2. In the annotated path, immediately after opening each paired post, interpose `StmtWorkDepth.mono` on the reached continuation **before** `CallPrefix.reach` or leaf inference. Its fresh inner pair can mention the result and heap. Park the two comparison goals separately by ID. In particular `LocalCalls.follow` treats remaining propositions as selected inputs and rejects unresolved parameters. Keep these comparisons out of that loop and out of the ordered input solver.
3. Let the existing `finishChain` leaf inference determine the innermost raw pair. Discharge parked comparisons inside out, then handle the original entry comparisons before reflexivity. Instantiate assigned metavariables first. Simplify only each determined left price with the supplied rewrite set, retaining a checked equality via Lean's simplifier and congruence. Preserve the call and instruction charges. Transport the comparison by that equality and use ordinary scoped unification with reflexivity for an inferred allowance. The equality proof can use local evidence. Only the resulting number crosses the binder. Keep explicit upper bounds available to ordinary comparison proofs.
4. Commit both assignments together. Reject unresolved hints, unknown raw prices and remaining out-of-scope dependencies. Report the first failing boundary, component and residual operand. Never assign an escaping expression directly or use pricing hints on preconditions, the source postcondition or contract matching.

## Acceptance probes for integration

Check the cap-free caller against the independent formula above and preserve the existing `repeated` refusals for ambiguous specifications, stale resource domains and the wrong embedding. Omit the size lemma and inspect the surviving projection. Separately require a later price mentioning a genuinely fresh result or heap after post substitution, with a checked rewrite for its work or depth. A raw returned number with no uniformity evidence must still fail. The three-pass entry example alone cannot validate that second boundary. No shared build or axiom check was run in this design pass.

## Private nested return check on the pinned library

The independent `Reapply.adjust xs n q` imports Traversal's Implementation. It binds `cap ← Implementation.increment n`, runs `boundedMap xs cap` and `boundedMap xs q`, then returns `xs`. Its only input fact is `xs.Contents heap a`. By `increment_total.consequence`, `raised` exposes only `args.head < value ∧ finish = heap`. The imported `increment_costBound` and `incrementDepth.property` give work 10 and depth 0 by `FunctionWorkDepth.of_uniform_depth`. No wrapper or extra premise was needed.

`source_path +local calls [raised, boundedMap_total_frame] via imports.Implementation.embedding` succeeded. The final goal closed with `⟨rfl, _, by assumption, by assumption⟩` for `out = xs ∧ ∃ cap, n < cap ∧ xs.Contents finish (updated q (updated cap a))`.

**Two distinct unguarded failures.** With the input hidden under a named `ready a`, the budget macro first reported `cannot determine the resource parameters at Complexity.Language.Examples.Traversal.sourceImportedFunction✝, supply the instantiated contract`. Spelling out the definitionally identical `adjust_onArgs (fun xs _ _ heap => xs.Contents heap a)` isolated the price problem. The unannotated `function_budget%` with `+local using [raised, incCost, boundedMap_total_frame, boundedMap_workDepth] via imports.Implementation.embedding` reported ``Tactic `apply` failed: could not unify the conclusion of `StmtWorkDepth.call_seq_uniform` `` at the **second map**. Both selected contracts contained the correct first update. The conclusion's operands were

```lean
callCost program (imports.Implementation.map.toFun Implementation.boundedMapId)
  (boundedMapBodyBound (Array.map (fun x => min (x + 1) value✝¹) a).size) + 2 + ?m.230
max (1 + 1) ?m.228
```

The target at the returned heap had `?m.192 ?m.193` and locals headed by `value✝¹`. This fails during rule application before the outer comparisons.

**Positive control.** Write `pass m` for the imported boundedMap callCost with `boundedMapBodyBound m` plus two. The independently specified function work and depth were

```lean
callCost program (imports.Implementation.map.toFun Implementation.incrementId) 10 +
  (pass a.size + (pass a.size + (2 * fieldCount (.buffer .nat) + 2))) + 2
2
```

The manual proof opened the function and applied `StmtWorkDepth.call_of_spec (nextBound := 2)` with both increment theorems transported by the actual embedding. Without that depth argument Lean did not infer the suffix from `max (0 + 1) ?m.67` against `2`. After substituting only the returned heap, `ram_source_calls +local using [boundedMap_workDepth, boundedMap_total_frame] via imports.Implementation.embedding` introduced the inner `StmtWorkDepth.mono`. Then `all_goals simp only [Array.size_map, pass, Nat.le_refl]` closed the proof. Removing just `Array.size_map` left `case body.budget` with `higher : n < cap` and `input : Buffer.Contents xs heap a`. Only the second pass differed, with `boundedMapBodyBound (Array.map (fun x => min (x + 1) cap) a).size` against `boundedMapBodyBound a.size`. No cap equality or depth goal remained.

The complete positive scratch file passed under the exclusive WSL slot 2 lock with `LEAN_NUM_THREADS=1 lean -j2`. Each of `raised`, `total`, `incCost` and `manual` printed only `propext`, `Classical.choice` and `Quot.sound`. Both refusal probes produced elaboration diagnostics without timeouts. No public Lean changes.

## Checked chapter on the public CallPrices build

Reviewed the pinned WSL `LocalCalls` and `CallPrices` modules. In [CallPrices.lean](../../ComplexityDocs/Verification/CallPrices.lean) both `function_budget%` and interactive `ram_source_calls +local` accept the same four contracts via the actual import embedding followed by `simp [Array.size_map]`. No manual call split or suffix depth annotation remains. The interactive final comparisons close by reflexivity. `prices` checks the inferred pair by `rfl` against the independent formula above for arbitrary arrays. The source proof also composes both outside frames from entry to final heap with `buffer_frame`. The existential cap remains in the contents specification.

With only `Nat.add_zero` substituted for the size identity, unguarded inference reported “the continuation's work cannot be fixed before the call” and retained `boundedMapBodyBound (Array.map (fun x => min (x + 1) value✝) a).size` in the second pass. The chapter's `#check_failure` emitted this same diagnostic. No heartbeat failure occurred.

The complete chapter passed in private WSL slot 2 with the same lock and settings. Scratch `#print axioms` for `raised`, `incCost`, `total`, `inferred`, `prices` and `bounds` listed only `propext`, `Classical.choice` and `Quot.sound` for each. Registration and the shared build remain with the coordinator.

# R87 Linked in-place traversal

## Actual caller

`Traversal.Alternating.adjust` in `FramedCalls.lean` calls the imported `Implementation.boundedMap` three times. The passes visit `xs p` at `h`, `ys q` at `h₁` and `xs q` at `h₂`, returning `ys` at `h₃`. The private probe imports `Examples.Language.AlternatingBudget`. It obtains each equation, snapshot and frame from `boundedMap_eval_frame`. The second input is `f₁.contents sep right` and the third is `f₂.contents sep.symm x₁`. The last frame carries the second view through the final left write.

`#print Implementation.boundedMap` showed the head
```lean
fun xs limit => Implementation.program.eval Implementation.boundedMapId
  (Env.cons xs (Env.cons limit Env.empty))
```
The named function takes its heap through `ExceptT Fault (StateT Heap Part) Unit`. Unfolding the wrapper identifies the original program and index without opening the traversal.

## First failure and existing route

Both `source_path calls` and ordered `ram_source_calls using` rejected the raw first proof at `FunctionTotal.renameCalls imports.Implementation.embedding first`. They expected `FunctionTotal Implementation.program …` and received `Implementation.boundedMap xs p h = Part.some (.ok (), h₁)`.

The public `FunctionTotal.iff_eval.mpr` suffices once the author restates the domain and postcondition. The one scratch adapter used
```lean
FunctionTotal Implementation.program Implementation.boundedMapId
  (fun args heap => args = Implementation.boundedMap_args xs p ∧ heap = h)
  (fun _ _ value heap => value = () ∧ heap = finish)
```
After introducing the arguments and substituting both equalities the witness is `⟨(), finish, run, rfl, rfl⟩`. The generated `boundedMap_total_iff` instead expects a specification over curried inputs. `FunctionTotal.cast_iff_eval` supports signature transport. The pure correspondence rule would require an unchanged heap.

## Paired check

One proof combines `TotalWP program adjustBody` and `StmtWorkDepth program adjustBody` on `⟨adjust_args xs ys p q, h⟩`. The first returns the second handle, the actual final heap and both updated snapshots. The latter keeps `price a.size b.size` and depth 2. After converting the three equations once, the tactic calls were

```lean
source_path calls [one, two, three] via imports.Implementation.embedding

ram_source_calls using [(boundedMap_workDepth a, one),
  (boundedMap_workDepth b, two), (boundedMap_workDepth (updated p a), three)]
  via imports.Implementation.embedding
```

The final observations use the third snapshot and frame. The numerical goals use `price`, `passPrice`, `updated`, `Array.size_map` and reflexivity. No traversal cost or recursion was reproved. The two intermediate snapshots needed for pricing were named independently of the evaluation equations.

## Recommendation

Convert a proved successful equation to an exact-entry total contract in the original table **before** applying `via`. Reuse the existing embedding and call input checks. Return both equalities. Preserve actual value and heap even for a unit result. Do not synthesize a snapshot, separation, a frame or a resource price from that contract. Prefer the existing `boundedMap_total_frame` in the general caller when no pointwise equations are already available.

## Initial validation

The private linked proof and the singleton adapter passed pinned slot 1 with `LEAN_NUM_THREADS=1 lean -j2`. Scratch `#print axioms` reported only `propext`, `Classical.choice` and `Quot.sound`. Withholding separation blocked the frame. A true equation for the second pass at the original heap or at the wrong cap failed to complete the WP. The ordered resource driver can advance with a stale equation and retain input obligations. A bare `fail_if_success` therefore failed as a test. Requiring complete solution rejected that case. The other caller's `Ramp` embedding failed before the final simplification, producing an unreachable-tactic warning in the control.

An extra diagnostic for the exact residual was queued when the shared gate took both locks. No retry or result claimed. The newly published `Complexity.Language.Eval.Pointwise` provides the same precondition and postcondition through `FunctionTotal.of_eval_at`. This is a source inspection. The checked initial probe used the adapter above. Testing the public rule and direct selected hints in local mode remains separate.

## r87-selection

The queued ordered-mode diagnostic subsequently returned. The stale second call left `h₁ = h`, the third call's left snapshot at the unconnected output heap and equality of that heap with `h₂`.

The [executable guide](../../ComplexityDocs/Verification/PointwiseCalls.lean) now uses the three generated equations directly. The WP selects `[third, first, second]`. The paired path mixes the same equations with the three original work and depth proofs. Both use `via imports.Implementation.embedding`. No singleton adapter, contract conversions or new cost proof appear in the chapter. The result fixes the right handle and third heap, both final arrays, the original body price and depth 2. The author still supplies the two intermediate snapshots through the frames, separation and the final right-view preservation. The last left pass uses the updated array's resource domain.

Checked the rejected calls unguarded in a separate private file. The stale second heap on the WP path and the unsupported cap on the paired path both reported `no source domain could be proved`. Listing the general first-call contract alongside the exact equation reported `multiple applicable source contracts`. The other caller's embedding reported `no resource contract for call`. Each diagnostic came from selection before continuation arithmetic. The correct equation was still local in both mismatched-input tests. Removing separation also prevented `heap_frame` from recovering the right view. These failures require no timeout or setting change.

The copied Windows chapter passed without warnings against pinned WSL in private slot 1 with `LEAN_NUM_THREADS=1 lean -j2 -R docs`. Scratch `#print axioms` on `PointwiseCalls.linked` and `FunctionTotal.of_eval_at` reported only `propext`, `Classical.choice` and `Quot.sound`.

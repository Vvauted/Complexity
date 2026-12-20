# R77 A mutable helper followed by two stores

## Initial r77-path reproducer for projected arguments

With the public r77-path modules, I tested the same `Samples.move`
body as in the guide under a generated `Samples.move_contract`.
The input predicate was

```lean
fun xs ys i j _ h => xs.Contents h a ∧ ys.Contents h b ∧ xs.Disjoint ys ∧
  i < xs.length ∧ j < ys.length
```

After `apply FunctionTotal.of_wp`, `intro args h` and
`rintro ⟨left, right, sep, hi, hj⟩`, the following stopped at
`@Stmt.read: Failed` even though the call exposed both transformed
contents at its returned heap.

```lean
source_path +access calls [boundedMapPair_total a b] via Samples.imports.Implementation.embedding
```

I supplied the two direct bounds for the mapped arrays in scratch.
For example the first was

```lean
have fi : args.tail.tail.head <
    (a.map fun (x : Nat) => min (x + 1) (args.tail.tail.tail.tail.head : Nat)).size :=
  (hi.trans_eq left.size_eq.symm).trans_eq Array.size_map.symm
```

With both bounds the read advanced. The first store stopped with
`no contents for args.get Var.here.there at the reached heap`.
The context had `Buffer.Contents args.tail.head finalHeap …` at
exactly that heap. This suggests a conversion issue between the two
presentations of the view. The corresponding body WP on
`Samples.move_args xs ys i j limit` with ordinary named parameters
already completes on r77-path using just the two view length bounds.

## Source-only guide

The guide imports `Examples.Language.TraversalComposition` and
`Complexity.Language.Verification.Path`. I selected the existing
`boundedMapPair_total` because its implementation updates both views,
and its postcondition supplies both transformed arrays on the returned
heap. The existing pair stops there. The guide adds a short caller
to exercise stores and a later load after that real imported call.
The existing `Buffer.clipHead` uses a scalar helper and ends with a
slice. The two calls in `Offer.relay` have no intervening caller store.

For arbitrary arrays, views, indices, limit and initial heap, the
successful path after naming the contract is

```lean
source_path +access calls [mapBoth] via Samples.imports.Implementation.embedding
```

The author provides entry contents, disjointness and the two bounds
in terms of view lengths. An inspection of the open postcondition
confirmed the following chain, writing `f x = min (x + 1) limit` and
using descriptive heap names.

1. The pair contract exposes `a.map f` and `b.map f` at the call's
   returned heap. The first load there yields `(a.map f)[i]`.
2. The store on `ys` at `j` writes this value, producing a successor
   with the updated right array.
3. The clear on `xs` at `i` starts at that successor. Its snapshot
   on the final heap is the mapped left array with cell `i` set to zero.
4. The last load on `ys` at `j` is an equation on the final heap.
   It still returns the mapped value. No heap equality or fabricated
   store equation is supplied.

The first guide version proved the body WP with normal fallthrough forbidden. The
remaining work is `Array.getElem_map` for the result, `heap_frame`
for the cleared cell and `assumption` for the final load. No local
proof adapter or generated local names are needed. This establishes
the two final read equations and return value. It makes no resource
claim and does not assert a complete final snapshot in the public post.

## Rejections and validation

Removing separation prevents the traversal input from being discharged.
Removing the destination bound prevents the driver from reaching the
conjunctive postcondition. A successful right read at the original heap
is present during the positive run. Applying it to the final read fails.
An initial negative script tried to solve all conjuncts on a blocked
WP and produced unreachable-tactic warnings. The checked version tests
whether the postcondition itself was reached.

The first scratch launcher wrote a different filename from the Lean
argument, corrected before testing. In the projected-input experiment
an attempted nested `rw [Array.size_map, left.size_eq]` reported the
parent WP as its target. Direct transitivity terms supplied the bounds
for the subsequent diagnostic. Neither appears in the guide.

The final `Effects.lean` check against r77-path exited 0 with no warnings
in isolated WSL slot 2 under the exclusive lock, `LEAN_NUM_THREADS=1`
and `lean -j2`. Scratch `#print axioms move_total` reported only
`propext`, `Classical.choice` and `Quot.sound`. The Windows guide matched
the checked file after removing the axiom command and normalizing line
endings. No registration, public library edit or shared build was made.

## r77-views resolves the projected entry

The same generated contract now closes through `FunctionTotal.of_wp`
with arbitrary `args` and entry heap. The public guide uses this
contract in place of the named-argument body theorem. The two entry
observations, separation and just `i < xs.length` and `j < ys.length`
suffice. No bound on a mapped array, manual projection of a view or
specialized call adapter is supplied. The path follows the helper and
both writes with the same command as before.

The postcondition quantifies over a witness of `i < a.size` so the
mathematical result can refer to `a[i]` independently of the entry
proof. The witness is `hi.trans_eq left.size_eq.symm`. The remaining
conclusions still identify the mapped result and both final reads.

The separation and stale-read controls remain. The missing-destination
control now attempts to supply the result's index witness. With `hj`
removed, the diagnostic stopped at the first store and requested
`j < (b.map (fun x => min (x + 1) limit)).size`. The positive run
produced no stop at the first read or either write.

The diagnostic and the clean Windows guide copied back into private
WSL slot 2 both passed on r77-views with the existing lock and settings.
The clean check exited 0 without warnings. `#print axioms` for
`ComplexityDocs.Verification.PathEffects.move_total` reported only
`propext`, `Classical.choice` and `Quot.sound`. No diagnostic options
were added to the guide.

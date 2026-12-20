# R88 contract families across three in-place passes

## First public selection build

The isolated copy of AlternatingBudget keeps the original program,
domain, postcondition, imports, prices, depth and R87 checks. The two
attempted substitutions were

```lean
source_path +local calls [boundedMap_total_frame] via imports.Implementation.embedding
```

```lean
function_budget% program adjustId on (adjust_onArgs (ready a b p)) +local using
  [boundedMap_total_frame, boundedMap_workDepth] via imports.Implementation.embedding
```

The first unguarded source failure was the final left observation at
`by assumption`. All three calls had been traversed. The context
included `args.tail.tail.head = p`. Writing `q` for
`args.tail.tail.tail.head`, the last observed array and goal were

```lean
Array.map (fun x => min (x + 1) q)
  (Array.map (fun x => min (x + 1) args.tail.tail.head) a)
updated q (updated p a)
```

Both were on `args.head` at the final heap. The inner map retained
the local cap projection rather than the equal external parameter
`p`. The equality was not definitional.

In the budget the first error was `Nat.le_refl` at the outer price
comparison. The third call contributed
`boundedMapBodyBound (Array.map (fun x => min (x + 1) arg✝¹) a).size`.
The goal was the sum of the three call charges, the jumps and the
return charge bounded by `?m.20`. The local cap in that sum cannot
escape to an outer work field. The later failures in `adjustBounds`
followed from this failed budget elaboration. No axiom report from
a failed declaration counts as validation.

The required mathematical model is the left snapshot after the first
pass. A general solution should use the established input equality
when forming that model and check it against the reached heap. It
should not guess the model from a requested work expression or add
a traversal-specific price rule. The scratch copies were retained
for retry.

## Independent diagnostic controls

The source and paired negative cases were run as unguarded tests so
each first error was visible. All eight stopped for a domain or
table reason before the final result or price comparison.

- Transport through `Ramp.imports.Implementation.embedding` found no
  matching contract in the current program on either path, despite
  the equal numeric callee indices.
- On the source path, listing only the concrete initial contracts for
  `a` and `b` left no applicable domain on the final visit. On the
  paired path, a framed family with only the two initial concrete
  work contracts left no applicable resource domain.
- Adding the distinct `boundedMap_total` family beside
  `boundedMap_total_frame` reported multiple applicable source
  contracts on both paths. The selector cannot decide between two
  valid postconditions from the shared input.
- With the separation premise removed only for a scratch refusal,
  the second call lacked `Buffer.Contents args.tail.head finalHeap✝ b`
  on the source path and `arg✝².Contents heap✝ b` on the paired path.
  An older observation suggests the array but cannot prove that it
  survived an interfering pass.

The unchanged explicitly specialized R87 file passed on the same
public build. Its `adjustTotal`, `adjustBudget`, `adjustBounds` and
`repeated` reported only `propext`, `Classical.choice` and `Quot.sound`.
All checks used isolated WSL slot 1 with the shared exclusive lock,
the pinned public imports, `LEAN_NUM_THREADS=1` and `lean -j2`.
No heartbeat or timeout caused the failures. The first build did
not justify a public Lean migration.

## Retest on r88-names

The original family terms passed in both proofs. The source path uses
`[boundedMap_total_frame]` and the paired budget uses
`[boundedMap_total_frame, boundedMap_workDepth]` with the same embedding.
Each proof specializes at the current view and heap to `a`, `b`, then
`updated p a`. The existing `cap = p` supplies the outer name. No local
adapter, extra normalization or intermediate snapshot was needed.
Separation and the returned frames still justify the intervening reads.
The R87 refusal, `repeated` and the price proof remain unchanged.
`Array.size_map` still justifies the last pass size in `adjustBounds`,
with work `price a.size b.size + 2` and depth 2.

In scratch I removed only `cap = p`, retaining both contents and separation.
Source selection ran, but `assumption` could not prove the final left
contents. The inner map used `args.tail.tail.head` where the postcondition
required `p`. Budget inference failed at `Nat.le_refl` with a third charge
containing `boundedMapBodyBound (Array.map (fun x => min (x + 1) arg✝¹) a).size`.
The local cap could not escape into the outer inferred work. This limits
exact inference even though the map size is mathematically independent
of the cap.

All eight earlier unguarded controls still failed as intended on source
and budget paths for the wrong embedding, stale contracts, missing
separation and ambiguous families. No failure involved a timeout or
heartbeat limit. In locked WSL slot 1, `#print axioms` on `adjustTotal`,
`adjustBudget`, `adjustBounds` and `repeated` reported only `propext`,
`Classical.choice` and `Quot.sound`. I compared the published file with
the checked migration after removing the scratch queries and checked
a fresh copy of the Windows file successfully under the same settings.

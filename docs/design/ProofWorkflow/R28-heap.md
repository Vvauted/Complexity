# R28 heap predicate transfer

## Interface agreed before checks

Import `Complexity.Language.Heap.ReadPredicate`. In `Complexity.Language.Heap`,
let `written : h.write ys j x = .ok h'`, `loaded : h'.read xs i = .ok v`
and `P : CellValue kind → Prop`. Both views have type `Buffer kind`.
The hit rules take `hit : (ys.object, ys.offset + j) = (xs.object, xs.offset + i)`.

* `read_after_hit written loaded hit : v = x`
* `read_write_pred_hit P written loaded stored hit : P v`, given `stored : P x`.
  Neither hit rule requires a prior range.
* `read_write_cases written loaded : h.read xs i = .ok v ∨ v = x`
* `read_write_pred P written loaded stored prior : P v`, given
  `stored : P x` and `prior : h.read xs i = .ok v → P v`.
* `read_write_forall P written stored prior : ∀ i v, h'.read xs i = .ok v → P v`,
  given the same stored fact and `prior : ∀ i v, h.read xs i = .ok v → P v`.

For independent `ys : Buffer τ` and `xs : Buffer σ`,
`read_before_of_miss written loaded miss : h.read xs i = .ok v` takes
`miss : τ ≠ σ ∨ ys.Disjoint xs ∨ (ys.object, ys.offset + j) ≠ (xs.object, xs.offset + i)`.
No predicate on the replacement is required here.

Split on the actual object and absolute cell. Use the successful load to
recover access conditions on a hit. On a miss reuse the exact read equality.
Different kinds and disjoint views already have exact frame rules.
Check an overlapping slice, misses, invalid accesses, missing evidence and
axiom dependencies in private WSL scratch. No changes to access semantics.

## Implementation and checks · 2026-12-20

The heap work covers frame reasoning and fact reuse in the round's
25/25/20/15/10/5 priority split. The coordinator owns traversal and integration.
The hit branch of `read_write_cases` is now `read_after_hit`, shared with
`read_write_pred_hit`. Here `write_eq_ok_iff` identifies the old object. `shapeExtends_write`
equates its size with the array observed by `read_eq_ok_iff`. This transports
the whole-view extent back to the old heap. The load also supplies the local
bound for `read_write_alias`. On a miss, `read_before_of_miss` applies the
existing exact frame. No private adapter or additional arithmetic was needed.

Direct WSL Lean compilation and a separate importing stdin probe passed under
the shared lock with `lean -j2`. No aggregate build was run.

* A length-one view wrote 8 at offset 1 into an object holding [2, 3].
  The whole view read 8 at index 1. Lean proved that the earlier read could
  not have returned 8, transferred a bound of 9, and lifted a prior universal
  bound of 4 to 8. A symbolic Boolean contract also transferred.
* After extracting the hit proof, the module and all scratch checks passed
  again. For an arbitrary successful result `v` at whole-view index 1, the
  two hit rules gave `v = 8` and `7 < v` directly. The earlier value 3
  violates this predicate. The slice and whole view have different handles
  and local indices, yet their absolute locations coincide.
* Lean rejected a reflexive hit claim at whole-view index 0. Assuming a
  hit there would equate 2 with 8. A hit on the separate natural array
  would imply `7 < 1`. Lean proved both location inequalities by contradiction.
* Each miss alternative recovered the exact old result without any store
  bound, using a Boolean object, a separate natural array and index 0 of the
  overlapping whole view respectively.
* The updated view violates the old bound
  of 4 at index 1 and the replacement-only predicate of equality to 8 at
  index 0. Out-of-bounds reads and writes, an overlong view and a wrong
  object kind retained their specific errors.
* `#print axioms` reported only `propext`, `Classical.choice` and `Quot.sound`
  for each of the six public results.

Authors no longer split aliases or reconstruct pre-write validity for each
predicate. They still supply the successful operations. A proven hit needs
only the stored predicate, a proven miss needs only the earlier observation,
and an unknown alias needs evidence for both possible values. These rules
prove no access, termination, width or cost guarantee. When following several
writes, try the exact rules first. Stop at a hit and continue to the preceding
heap on a miss. Calls still require an explicit effect contract.

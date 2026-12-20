# R76 intermediate store

## Initial probe on `r76-call`

The source-only probe imports `Complexity.Language.Syntax` and
`Complexity.Language.Verification.Path`. The polymorphic `Stmt.callOfEq`
case succeeded with `source_path calls [callee]` at an arbitrary signature
equality. In the writer, `intro args h written` followed by plain
`source_path` stopped after the sequence step. The expected reflexivity
proof instead met an existential for a source state. Adding
`using [written]` left the same failure. On this build the writer needed
`dsimp only [Entries.put_onArgs] at written` before `source_path`.
The reader already has a visible read after unpacking its conjunction.

## Caller

The manual proof applied both WP call rules, substituted the first outputs,
stepped through binding, assignment and store, supplied `Heap.read_write`
and projected the last result. After opening the two store premises,
`source_path calls [putTotal mid, fetchTotal final 1]` followed by
`exact ⟨rfl, rfl⟩` suffices. The same domain still supplies both successful
stores. No additional read, resource proof, hint or private adapter is used.

## Private source controls

* With the first store available only as a delayed implication, the input
  stayed open before the final postcondition. Assumption failed. Applying
  the delayed proof discharged the input and reflexivity closed the result.
* Delaying the second store stopped the path at that write. Retrying the
  reader alone failed there. Restoring the equation and supplying just the
  reader resumed the same path successfully.
* Selecting the reader first or adding an unused writer after the reader
  failed. A return followed by an arbitrary suffix rejected a contract and
  closed without it, preserving the original state and return value.
* The transport probe kept the signature list, index, signature equality,
  precondition and postcondition abstract. The contract used both casts.
  After `Stmt.callOfEq` and a skip, the returned witness and postcondition
  established the existential at the reached heap without eliminating
  the signature equality by hand.

## Validation

Both the independent source check and the full guide passed in isolated
WSL slot 1 under the exclusive lock with the pinned public path,
`LEAN_NUM_THREADS=1` and `lean -j2`. The full guide retained work 167 and
depth 1, including refusal at 166 or depth 0 and the prior heap, payload
and missing-index controls. Scratch `#print axioms` reported `propext`,
`Classical.choice` and `Quot.sound` for `checkTotal`, `budget` and both delayed
proofs. The early return, transport probe and `heapOnly` used only
`propext` and `Quot.sound`.

## Final guide on `r76-coordinates`

The writer passed with `intro args h written`, plain `source_path` and
`exact ⟨rfl, rfl⟩`. The generated predicate now supplies the store equation
directly. The guide drops the explicit `dsimp`. The caller proof and both
store obligations are unchanged.

The source-only run passed again with all private controls, including the
abstract signature transport. The full guide passed separately under the
same slot 1 lock and settings, retaining work 167, depth 1 and all refusals.
`#print axioms putTotal` gave `propext` and `Quot.sound`. The other axiom
reports matched the initial build.

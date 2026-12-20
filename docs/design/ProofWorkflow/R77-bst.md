# R77 Rotation and reconnection

## Different sources of write authority

In `Rotation.lean`, in `rotateRight_eval`, both arrays are observed at entry. The child equality identifies the second address. Both reads precede either write. The contract needs two actual equations, both final arrays and the source result. The left rotation already reuses this proof by swapping columns.

In `RotationTree.lean`, `Rep.write_left_exists` and its mirror obtain a store from `Heap.write_exists_of_read`. They also rebuild the represented node. After recursion, `Change.replace_left` and its mirror use the returned representation, inorder equality and frame. In `Rep.replace_left_after`, `node_reads_frame` supplies the parent read on the returned heap. The store uses that read. Absence from the new subtree, preservation of the sibling and frame inclusion still need tree reasoning. A whole-array snapshot would add an obligation here. Keep these calls and the real intermediate heaps.

## Existing mechanisms

`Buffer.writeM_spec` already passes both a write and updated contents into the monadic continuation. `mvcgen_views` adds `CellUpdate.of_write` and `view_access` uses `ViewHistory.derive?` for the next view. History follows local updates, prefers separation (either direction) or a proved miss, and can use `afterStore` for a potentially overlapping view of the same kind. `CellUpdate` alone does not imply execution of a store. A skipped write can satisfy it.

## Private rotation probes

The inputs are `L : l.Contents h a`, `R : r.Contents h b`, `sep : l.Disjoint r`, `i : x < a.size`, `j : y < b.size` and `eq : a[x] = y`. This proof of the original right rotation result succeeded with no statement inspection.

```lean
obtain ⟨m, first, updated⟩ := L.write_exists i b[y]
fail_if_success (clear sep; have : r.Contents m b := by heap_frame)
have right : r.Contents m b := by heap_frame
obtain ⟨t, second, final⟩ := right.write_exists j x
refine ⟨m, t, ?_, first, second, by heap_frame, final⟩
source_replay Implementation.rotateRight_eq using [L.read i, R.read j] simp [eq]
```

The negative checks preservation of the original `b`. Overlap need not prevent the second write itself. The second write needs current evidence at `m`. The last frame goal follows from the first updated array, the second equation and separation in reverse.

For `TotalWP Implementation.program (Implementation.program.body Implementation.rotateRightId)`, the return predicate requires result `y`, an intermediate heap with both equations and both updated arrays at the returned heap. With the named child read, `source_path +reads` consumed both loads. Immediately retrying failed at the first store. Adding `first` let the path advance to the second store where retrying again failed. Supplying `second` reached the postcondition. The direct final `heap_frame` failed on the projected state heap. After `change l.Contents t (a.set x b[y] i)`, it succeeded. Normalizing the reached state projection matters for reuse.

The monadic route already handles both writes. To recover the original existential order, first prove `∃ v t, Implementation.rotateRight l r x h = Part.some (.ok v, t) ∧ (v = y ∧ ∃ m, …)` with the same equations and arrays, then unpack it and substitute the return equality. With `open scoped Std.Do Part.TotalCorrectness` the proof of this intermediate claim was

```lean
apply eval_of_triple
subst y
rw [Implementation.rotateRight_eq]
mvcgen_views
rename_i t second final changeRight
exact ⟨True.intro, _, by assumption, second, by heap_frame, final⟩
```

Without the scoped opens the first attempt stopped at a quantified entry-heap WP. With them the return equality reduced to `True`, so `rfl` there was a type error. The witness for the intermediate heap is determined by `second`. The extra packaging and generated names are real adaptation. For a new triple with this postcondition use the existing route directly.

Final private slot 1 check with pinned imports, `LEAN_NUM_THREADS=1` and `lean -j2` passed. Only the experimental `mvcgen` warnings remained. Scratch `#print axioms` for all three proofs reported `propext`, `Classical.choice`, `Quot.sound`. The recursive contract discussion is source inspection. The probes exercised the actual right rotation.

## Proposed boundary

For an ordinary proof, take a fully determined `h.write xs i value` and introduce a fresh heap, successful equation, updated contents and a local `CellUpdate.of_write` for history. Use current contents or `ViewHistory.derive?` on demand and the bound handling of `view_access`. Apply `Contents.write_exists` once. In a statement WP, extract the same inputs from the reached write and feed the equation into `TotalWP.write`. Prefer existing equations. Keep the derived view local to the successful step, with rollback on failure. No eager frame traversal. A read-only witness can justify `Heap.write_exists_of_read` but cannot supply a named array. Leave this weaker case explicit unless needed.

## Published store API

Checked both directions directly in scratch with `r77-store-api`. The first write records the update that supplies the opposite column on the intermediate heap. The second gives the final writer snapshot. `heap_frame` proves the survivor and the separate arbitrary-kind two-write frame. Public `Rotation.lean` uses this proof for the right rotation and keeps left rotation by symmetry. The author still supplies both addresses and payloads, the two original views, both bounds, separation and the child equality. Replay takes the two read projections and the child equality directly. No local adapter or new premise.

The first negative harness tried clearing a bound used in the dependent postcondition. Lean warned that the store was unreachable. Replaced it with a request at index `a.size`. This, a stale heap and a missing second view were rejected. Two writes to the same view succeeded with only the two original size bounds.

The independent overlap probe exposed a bound issue. With `L R i j` as above, no separation and no child equality, try

```lean
heap_write h.write left x b[y] as mid first updated
heap_write mid.write right y x as last second now
```

The second step reported `missing index bound for the current write` on `y < (left.afterStore x b[y] right b).size`. Here both arrays have type `Array Nat`. On that exact goal `simp only [Buffer.size_afterStore]` made no progress. Inserting a local bound proved by `rw [Buffer.size_afterStore]; assumption` succeeded. The resulting `now` correctly failed to typecheck as `right.Contents last (b.set y x j)`. Reuse the explicit size rewrites from `view_access` in the general tactic. No such extra bound is used in public code.

Slot 1 checked the migrated file with the private controls appended. Final run with the explicit bound only in the overlap control passed without warnings. Scratch `#print axioms` for both rotations, `contents_of_rotation_writes` and all three controls reported only `propext`, `Classical.choice` and `Quot.sound`.

## r77-step2 resolves the overlap bound

Removed the local bound and reran both stores with only the entry snapshots and original bounds, without separation. The strengthened conclusion retains both equations and asks for an existential bound and `right.Contents last ((left.afterStore x b[y] right b).set y x bound)`. Lean inferred the bound from `now` in `exact ⟨mid, last, first, second, _, now⟩`. The control `fail_if_success have : right.Contents last (b.set y x j) := now` passed. It checks that the generated observation cannot directly justify skipping a potentially interfering update.

Pinned slot 1 passed without warnings. Scratch `#print axioms` for the overlap and separated controls, both rotations and the survivor theorem reported only `propext`, `Classical.choice` and `Quot.sound`.

## r77-path on the declared right rotation

With the original inputs and full `TotalWP` postcondition above, this private proof succeeded without any supplied write or read equations.

```lean
subst y
source_path +access
exact ⟨rfl, _, by assumption, by assumption, by simp only [State.tail]; heap_frame, by assumption⟩
```

The two generated equations identify the same intermediate heap. The returned heap is the second successor. Both snapshots and both cell updates remain available. Keeping `y` also worked with `source_path +access using [childRead]` for `childRead : h.read l x = .ok y`. The named read was already local, so a separate check passed the proof inline with `using [show h.read l x = .ok y by simpa only [eq] using L.read i]`.

Direct `heap_frame` failed in both versions. The survivor target still contained `{ …, heap := nextHeap }.tail.tail.heap` after the two reads. Simplifying only `State.tail` on that conjunct sufficed. This is a remaining projection normalization issue.

The stop test used the same body with an existential payload to allow withholding bounds. Removing the left snapshot or removing the root bound and its dependent equality blocked the first step. Delaying the child bound left a Nat read. Restoring that bound and keeping the original middle read while withholding the right snapshot left a Nat write. The first write equation was already provable by assumption with an inferred successor. Retrying failed until the right snapshot was restored, then the two equations closed the existential. Delayed facts were held behind `Unit → …`, testing available evidence rather than logical impossibility.

Pinned slot 1 passed without warnings. Scratch `#print axioms` on both full proofs and the stop test reported only `propext`, `Classical.choice` and `Quot.sound`. Kept `Rotation.lean` unchanged. Its source equation already exposes the two writes directly without a WP conversion.

## r77-coordinates resolves the final heap projection

Retested the same full right-rotation WP with both `subst y` followed by `source_path +access` and the named `source_path +access using [childRead]` variant. Both now close with

```lean
exact ⟨rfl, _, by assumption, by assumption, by heap_frame, by assumption⟩
```

The reflexive result, intermediate heap, two actual writes and both final arrays remain in the postcondition. Neither proof needs a projection rewrite or a generated heap name. Pinned slot 1 passed without warnings. Scratch `#print axioms` for `rotationWP` and `rotationHint` reported only `propext`, `Classical.choice` and `Quot.sound`.

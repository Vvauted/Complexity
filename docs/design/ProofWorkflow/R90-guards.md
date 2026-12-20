# R90 integrated guard checks

I checked the public r90-integrated modules in isolated WSL slot 1 with the shared lock, one Lean thread and `lean -j2`. The private generated `Cells.observe` writes through x and reads through y. `Cells.update` performs the same write and calls `readBack y j`. Neither needs a disjointness hypothesis or a snapshot. No Offer declarations enter the proofs.

## Successful selection

Given `h.read y j = .ok b` and `h.write x i a = .ok f`, all of `heap_frame`, `source_path +access` and `source_path +access +local calls [reader]` proved the final read or return on f with value

```lean
if (x.object, x.offset+i) = (y.object, y.offset+j) then a else b
```

The source family at n requires the successful read at n and returns n with the same heap. The resource family restricts the generated reader budget to this domain and uses `mono_bound` to add n to work, leaving depth unchanged. This makes selection observable in the price. Both work and depth of `function_budget%` with `+local using [reader, priced]` agreed by `rfl` with the ordered pair explicitly specialized at the conditional. The extra n is slack in a proved bound.

A direct final observation c took priority over history in source selection. Object inequality gave b. Equal objects and physical indices with reader validity and index bound gave a. The last two cases passed both source selection and direct framing. Two successive Nat writes and a Nat write followed by a singleton frame with its changed observation both produced nested conditionals with the latest change outermost.

## Refusals

* Removing the prior read, singleton effect or changed read individually stopped `heap_frame`. Nearby offsets, the earlier changed cell and an unrelated heap did not fill the gaps. Neither unconditional a nor unconditional b followed from the complete unknown-alias inputs.
* With an existential heap or payload still open, framing failed and the witness remained available for explicit assignment. Supplying f or the conditional respectively let the same tactic finish.
* Two current reads with distinct variables b and c yielded multiple applicable source contracts and multiple applicable resource contracts for `Cells.readBackId`. Ordered `reader b` succeeded. Removing the competing observation let paired local selection finish. Hilbert's low-level newest-first traversal in R90-history does not make two applicable family instances unique.

## Mixed-store gap

```lean
(before : h.read y j = .ok b) (u : Buffer .bool)
(first : h.write u k true = .ok m) (second : m.write x i a = .ok f)
⊢ f.read y j = .ok (if (x.object, x.offset+i) = (y.object, y.offset+j) then a else b)
```

Here x and y are Nat views. The first attempt reported `heap_frame failed. Use heap_frame_steps to see the obligations.` These two steps passed on the same inputs.

```lean
have previous : m.read y j = .ok b := by heap_frame
heap_frame
```

The typed history search collects same-kind writes. A heterogeneous write can still transport the old observation by ordinary framing. A possible improvement is to try that existing transport for the earlier observation at m before abandoning a same-kind conditional step. Keep the payload type check and both endpoints.

For `Cells.update` starting at m, local source selection reported `could not establish the selected source input` at `f.read y j = Except.ok b`. In the initial scratch proof an intermediate `have` immediately after the rejection gave `expected a read, contents, disjointness or frame goal`. I did not establish the cause of that secondary diagnostic. Proving the intermediate read before `FunctionTotal.of_wp` succeeded. After argument substitution, `fail_if_success (clear seen; source_path +access +local calls [reader])` passed and the same path with seen present produced the exact conditional and heap f.

The final guard file exited successfully. A scratch tactic caught and printed refusal messages while restoring the proof state. No timeouts or unsound acceptances were observed. Across the successful source, budget and guard checks, `#print axioms` reported only subsets of `propext`, `Classical.choice` and `Quot.sound`.

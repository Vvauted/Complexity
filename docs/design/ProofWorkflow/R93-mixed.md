# R93 mixed stores and a borrowed helper frame

## Baseline and author obligations

Before deployment, the two proposed PointReads examples both stopped at `heap_frame failed. Use heap_frame_steps to see the obligations.` A Bool store preceded a possibly aliasing Nat store in one. A borrowed frame followed the Nat store in the other.

In private generated Cells callers, `update` stores a bit, stores a Nat, then calls `readBack y j`. `markLast` reverses the stores. Given the old read at h and both successful writes through m to f, both `source_path +access +local calls [reader]` and `function_budget%` with `+local using [reader, priced]` stopped at the same input in both orders.

```lean
f.read y j = Except.ok b
```

The old b is only one possible answer. The manual source proofs passed by stating `m.read y j = .ok b` for the first order or the conditional read at m for the reverse order, each proved by `heap_frame` before WP introduction. In an initial scratch attempt after a failed path probe inside WP, the intermediate proof instead reported `expected a read, contents, disjointness or frame goal`. No intermediate assertion remains in the automated proofs.

## Focused WSL build

I used the published Heap.CellHistory and Heap.Automation with the available source and budget dependencies in isolated slot 1 under the shared lock, `LEAN_NUM_THREADS=1` and `lean -j2`. Both source proofs now produce the returned value below and heap f with only the final pair of reflexive equalities left to the author.

```lean
if (x.object, x.offset+i) = (y.object, y.offset+j) then a else b
```

The reader contract at n requires a successful read of n and returns it without changing the heap. For an observable price choice, I restricted the inferred reader bound to that domain and used `mono_bound` to add n to work while retaining depth. The extra n is slack. In both orders, inferred caller work and depth agreed by `rfl` with ordered contracts specialized at the displayed conditional. Source correctness uses no budget.

A separate generated `withHelper` stores the Nat, calls `touch` on scratch, then calls the reader. The helper proves `Buffer.PreservesOutside.write` and exports only the borrowed frame, leaving the actual returned heap fresh. With scratch disjoint from y, `source_path +access +local calls [touches f, reader]` proved the conditional value and retained the frame. No store equation on the fresh heap or helper implementation was supplied to the reader.

## Guards and guide

Removing the old read or either write individually prevented each complete source proof. Removing helper separation also blocked completion. A bare path can succeed with a residual WP when a store is missing, so the deletion controls included the final proof step. Scratch lint reported unreachable final steps where selection itself rejected the input.

The chapter tail keeps just the mixed write and borrowed frame with deletion of the Bool transition or separation. I checked the edited chapter under its original import with additional private controls appended. A known object miss between two conditional writes passed and dropping the inequality failed. A neighboring observation did not replace the prior read. A missing Nat store, unconditional old payload and open existential payload were refused. Assigning the conditional witness restored framing.

Both final scratch checks exited successfully. `#print axioms` on the two source results, both local budgets, the helper caller and the extra framing proofs reported only `propext`, `Classical.choice` and `Quot.sound`. No heartbeat failures or timeouts occurred. The clean downstream rebuild belongs to the coordinator.

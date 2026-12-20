# R93 · Conditional reads across helper frames

## Existing pinned driver

The private `across` proof starts from `h.read y j = .ok b` and `h.write x i a = .ok m`. At m two disjoint scratch views u and v have known contents. Both are disjoint from y. Neither writer needs to be disjoint from y. I used `boundedMap_eval_frame u p` at m, then `boundedMap_eval_frame v q` at its returned heap r with `fu.contents uv t`. The conclusion retains both actual evaluation equations and quantifies over any successful `s.write z k c = .ok f` from the second returned heap s. The first unsolved goal was

```lean
⊢ f.read y j = .ok (if (z.object, z.offset+k) = (y.object, y.offset+j) then c
    else if (x.object, x.offset+i) = (y.object, y.offset+j) then a else b)
```

Direct `heap_frame` failed. Even stopping at s before the last write failed for the inner conditional. This passed on the same path without additional assumptions.

```lean
have changed : m.read y j = .ok
    (if (x.object, x.offset+i) = (y.object, y.offset+j) then a else b) := by heap_frame
have through : s.read y j = .ok
    (if (x.object, x.offset+i) = (y.object, y.offset+j) then a else b) := by heap_frame
heap_frame
```

For the opposite direction `reverseRead` starts with the write through x, takes the same two frame shapes protecting x, then writes b through y and reads x. The goal is `f.read x i = .ok (if (y.object, y.offset+j) = (x.object, x.offset+i) then b else a)`. Direct search failed. Just `have through : s.read x i = .ok a := by heap_frame` followed by `heap_frame` passed. No original read of x was needed.

The old `visit` transports fixed payloads recursively. Its conditional fallback runs only on the original goal. `CellHistory.collect` takes same-kind writes and singleton absolute frames as edges, so it cannot cross the two borrowed frames. A combined search needs both directions of composition and should retain the newest conditional outermost.

## Controls

Unguarded removal of `v.Disjoint x` stopped the read at s. Replacing the second frame's start r by an unrelated heap also failed. A disconnected r → s → r cycle with a read only on h and a final write on s failed to supply the conditional on f. Each produced `heap_frame failed. Use heap_frame_steps to see the obligations.` No timeout counted as evidence.

The old control with a reverse frame s → r and an actual source at m passed with the manual read at s. Lean flagged the unused reverse edge in the successful proof. The new scratch version names this deliberately redundant hypothesis `_back` and leaves it in scope during search.

## Focused public CellHistory and Automation build

I reran both original paths with only `heap_frame` at their final goals. Both passed without intermediate observations, as did the formerly blocked conditional read at s. The reverse-edge case also passed directly, retaining checks that clearing the originating store or the second separation prevents the fixed read at s and that neither unconditional a nor unconditional b follows at f.

The separate unguarded file produced exactly five `heap_frame failed` diagnostics. The cases were missing second separation and disconnected second start, each at s and again after the final possibly aliasing write at f, plus the disconnected two-edge cycle at f. The valid inner conditional in the same file succeeded. No heartbeat failure, prolonged refusal or unexpected success surfaced.

Both versions used isolated WSL scratch, exclusive slot 2, `LEAN_NUM_THREADS=1` and `lean -j2`. The successful files printed only `propext`, `Classical.choice` and `Quot.sound` for `across`, `reverseRead` and `cycleWithSource`. The focused rerun had no warnings. These checks exercise the heap driver directly. Source selection and price discovery await the downstream rebuild.

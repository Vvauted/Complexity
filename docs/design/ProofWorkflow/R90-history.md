# R90 • Conditional read history

## Direct interface

I imported the pinned `Complexity.Language.Heap.CellHistory` in private
WSL slot 2. A scratch tactic took the determined left side of an equation,
called `CellHistory.derive? read`, checked the returned payload against the
argument of `.ok` by definitional equality, checked the inferred proof type
against the whole goal, then assigned that proof. No simplification, frame
tactic or value-directed search. An initial scratch elaborator passed a proof
where `closeMainGoal` expected a name. Explicit checked assignment resolved
that harness error.

## Checked successes

* Unordered observations at `f` and `h` with a singleton frame between them
  recovered the read of `y[j]` at `f`. Both views and indices were arbitrary.
* Two writes and, separately, two abstract frames with observed outputs
  followed `h → mid → f`. For locations X, Y, Z, each formed as
  `(view.object, view.offset + index)`, the exact result was
  `if Z = Y then c else if X = Y then a else b`. No disjointness or
  alias decisions were supplied. A competing disconnected edge, cycle and
  unrelated final observation did not displace the connected proof.
* A direct current read of the requested view won over a possible history
  through a write to a different view. The prior and write hypotheses were
  unused in the checked proof.
* A Boolean store followed by an abstract frame recovered the analogous
  conditional over Boolean payloads.

`#print axioms` reported `propext` and `Quot.sound` for the abstract frame
cases and direct priority. The Nat store chain and mixed Boolean chain
also used `Classical.choice`.

## Unguarded refusals

The following requests all reported `no history for f.read y j`, the
scratch diagnostic emitted only on `none`.

* Missing outgoing observation, missing prior reader, or missing frame.
* The changed cell observed only at entry, the outgoing observation at
  `i+1`, or the prior reader at `j+1`.
* A Boolean singleton effect and matching Boolean post-read offered for a
  Nat request.
* A write from an unrelated intermediate heap, the same disconnected
  component with a return edge and matching cell observation, or a self-loop.
* A successful write without an earlier observation of the other view.

With both the write and prior read present, requesting the old payload
unconditionally instead reported `different value` with the full conditional.
All failures were explicit Lean diagnostics at the tactic, with no resource
errors. This distinction matters for integration. Discovery can succeed
even when a proposed unconditional result needs an additional alias argument.

The tests exercise priority over a derived chain. Multiple direct matches
are scanned in reverse local order, including same-view observations generated
by writes. No preference among propositionally equal spellings was assumed.
Authors still need connected endpoints, the typed reader at its own index
and actual outgoing values. No public Lean edits or shared builds.

## Integrated path on LastStore

With r90-integrated I imported `Examples.Language.LastStore` and
`Complexity.Language.Verification.Path` in private slot 2. The existing
`Ops.probe` writes `xs[i] := u`, writes `xs[j] := v`, then reads
`ys[k]`. Both views and all indices remained arbitrary. No disjointness,
coincidence or distinct-store premise was added.

First I checked `FunctionTotal` at the exact generated arguments and
entry heap. I supplied only the second write from `mid` to `f`, the read
of `ys[k]` at `h` returning `b`, and the first write from `h` to `mid`,
in that order. No arrays were available. After `FunctionTotal.of_wp`
and entry substitution, `source_path +access` followed both real stores
and the load. `⟨rfl, rfl, by heap_frame⟩` checked the exact result, the
final heap `f` and the outside frame for the union of the two cells.
Writing I, J and K for the respective object and absolute offset pairs,
the result was `if J = K then v else if I = K then u else b`.

I also reproved the full original `probe_total` contract, including the
updated contents and frame. The proof after `apply FunctionTotal.of_wp` was

```lean
rintro args h ⟨left, right, hi, hj, hk⟩
have prior := right.read hk
source_path +access
refine ⟨hi, by simpa only [Array.size_set] using hj, hk, by assumption, rfl, ?_⟩
heap_frame
```

Here the path constructed the stores. Omitting the one entry projection
still reached the postcondition through the view history. The indexed
nested `Buffer.afterStore` expression required
`simp only [Buffer.afterStore, Array.getElem_mapIdx]` instead of `rfl`.
Both proofs passed. For callers already carrying a scalar observation,
the first route avoids requiring a snapshot of the reader.

Unguarded controls on the exact-entry proof confirmed the stopping points.
Removing the prior read left `TotalWP` at `Stmt.read` on `f`. Supplying the
second write from `h` left `Stmt.write` after the first store. Demanding
unconditional `v` left the nested conditional equal to `v`. These were
ordinary proof failures. All three successful derivations reported only
`propext`, `Classical.choice` and `Quot.sound` under `#print axioms`.
No new program, public Lean edits or compiler changes were needed.

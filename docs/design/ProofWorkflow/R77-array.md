# R77 array writes and current observations

## Recommendation

Use one operation for a requested typed write on a **specified current
heap**. Return the actual successor heap, the successful equation, and
the new observation of the writer. Make the observation available to
the next operation without the caller spelling out its array expression.
The existing `Buffer.Contents.write_exists` already gives exactly that
result when contents and a bound are in hand. No new execution
semantics or duplicate heap theorem is needed.

The most useful additional work is finding the **current** observation
when views alternate and proving the ordinary index bound. With a
direct current snapshot, use it immediately. Otherwise try transporting
a selected earlier snapshot to the requested heap by `heap_frame` on
demand. The goal of that transport names the earlier snapshot, so it
must fail if a hit changed its contents. Keep the intermediate equations
for source replay and later frame reasoning. No eager refresh of every
view is needed. Where only validity is known, `Valid.contents` gives an
existential array and `Contents.size_eq` converts a view-length bound.
This route cannot identify that array with a particular old snapshot.

## Automaton

The complete `Seen.store` and `Seen.copy` proofs were checked from
Table in scratch. The production R74 split uses the edge value identified
by `found`, then the selected `seen.read` rule for both lengths, link
and both edges on the original heap. It consumes the six equations from
`seen.copy qlt grow` and the resulting `Seen` at the last heap. It
does not construct the stores. The six destinations are the four
cells of row `f+1` followed by the links of `q` and `f`. Link and edge
payloads still come from the initial table, even as the target table
changes. A tactic must not replace them by reads of the latest heap.

In `Seen.store`, the row bound and `s.room` give `k < a.size`.
`s.contents.write_exists valid v` immediately provides the next
heap, equation and native `Array.set` snapshot. The statement uses
`put`, an abbreviation for `Array.setIfInBounds`. With the initial
contents exposed and the equation in context, `heap_frame` reconstructed
the native update after clearing the returned snapshot. Even with the
snapshot present, it did not close the `put` goal directly. The actual
proof uses `simp only [put, Array.setIfInBounds_def, dif_pos valid]`.
Size preservation supplies room. The proof by cases on the updated
index uses `hv : v < a.size` at a hit and `s.small` elsewhere. That
value invariant is stronger than heap validity.

The repeated work in `copy` is threading each returned witness, proving
row arithmetic, simplifying sizes through successive puts and packing
the nested existential result. The genuine inputs include `grow`,
`hq`, the old payload bounds from `s.bounded` and room for the new
state number. A raw contents operation alone would lose `Seen.small`.
For this client, keep `Seen.store` or let an author explicitly select
a rule of that shape, consuming the current observation and returning
a stronger one. The rule must still prove every extra condition.
Do not teach a general heap operation about rows or `clone`.

## Independent checks

- Reproved the full `FrameAutomation.fillTwo` statement. Obtain the
  initial replicated array with `heap_frame` after allocation. Bind
  `⟨b, first, once⟩` and then `⟨c, second, updated⟩` directly from
  `initial.write_exists` and `once.write_exists`. This avoids throwing
  away and reconstructing the two snapshots. The outside frame follows
  by `heap_frame`, stale zero contents fail there and uniqueness proves
  the explicit negation. Plain destructuring is sufficient here.
- For arbitrary Nat payloads and for Boolean true then false, two stores
  to the same index reused the first updated observation directly.
  `by simpa using hi` transports the index proof across `Array.set`.
  Simplification collapses the two updates to the last payload. The
  original snapshot could not be framed unchanged.
- In a disjoint pair, construct the first write from the left contents,
  prove `y.Contents mid b` via `heap_frame`, then use that fact to
  construct the second write. The updated left array survives on the
  second heap. Removing separation blocked the middle frame.
  `Contents.write_of_disjoint` is the direct alternative.
- For the shifted alias case from `FrameAutomation.aliasUpdate`, start
  from writer validity and length greater than one. Construct both
  writes through the writer, first at one then at zero. With equal
  objects, view offset one past writer offset and a nonempty observed
  view, `heap_frame` proved the update at view index zero followed by
  the miss. It rejected both stale contents and claimed disjointness.
- In the Boolean control, clearing the range left arithmetic unable to
  supply it. A handle alone did not yield validity. `heap_frame` could
  not create an existential write. The initial equation could not be
  reused at the middle heap. When an exact successful read already
  exists, `Heap.write_exists_of_read` offers existence alone. Use
  `Contents.write` to update a known snapshot from an existing equation.

The actual traversal body in Traversal uses `current.advance bound
written` after receiving a successful write from its verification
condition. Constructing a separate successor there would require
reconciling it with the given execution. Keep that direct proof.

## Returning to the first view

The three-write check passed for disjoint `x` and `y`. This is the
ordinary Lean proof fragment on the actual successive heaps.

```lean
obtain ⟨h₁, first, current⟩ := left.write_exists hi u
have next : y.Contents h₁ b := by heap_frame
obtain ⟨h₂, second, kept⟩ := next.write_exists hj v
fail_if_success have : x.Contents h₂ a := by heap_frame
have again : x.Contents h₂ (a.set i u hi) := by heap_frame
obtain ⟨h₃, third, result⟩ := again.write_exists (index := i) (by simpa using hi) z
refine ⟨_, _, _, first, second, third, by simpa using result, ?_⟩
heap_frame
```

The goal on return to `x` has to repeat the **updated** array. A
general operation could use the type of `current` to obtain this
expression, then discharge only that frame and the transported bound.
The final proof retains the second payload in `y` and the last one
in `x`. This is the strongest motivation here for automation beyond
ordinary `obtain`.

## Validation

The final combined scratch file passed in private WSL slot 1 with the
exclusive lock, pinned imports, `LEAN_NUM_THREADS=1` and `lean -j2`.
An initial Boolean control had a misindented nested tactic. Correcting
the test indentation allowed it to run. No proof limits changed.
`#print axioms` reported only `propext`, `Classical.choice` and
`Quot.sound` for `Seen.store`, `Seen.copy`, `fillTwo`, `overwrite`,
`alternate`, `shifted`, `changeFlag` and `returnToFirst`.
No public Lean source was edited in this initial investigation.

## Public store API and checked guide

The public `r77-store-api` was tested in the same isolated slot.
`docs/ComplexityDocs/Verification/Store.lean` imports the store tactic
and frame automation. Its Windows source was copied byte for byte to
scratch and compiled without diagnostics. No registration was changed.

In `returnToFirst`, three calls to `heap_write` produced the actual
heaps and equations. The second and third writes recovered their
respective views from the recorded updates. This removed both explicit
intermediate frame goals above and the manual transport of the index
bound. The user still supplies initial contents, both index bounds
and disjointness, simplifies the repeated update at the same cell,
and uses `heap_frame` for the final observation of the other slice.

In `shifted`, both writers are Boolean. The base and shifted view
share an object. Base index one is view index zero. The second store
uses the shifted view as its writer at index one. Its result includes
the first change through `afterStore`. The actual final reads return
true at zero and false at one. The author uses object and offset
equalities to prove the hit and the returned size equality to justify
the final reads. There is no manual construction of the middle view.

Controls rejected an out-of-range index equal to the array size,
a Nat payload on a Boolean view, missing initial view contents and
stale snapshots. In a separate Nat-to-Bool scratch sequence the
second store succeeded with disjointness and failed when it was
cleared. A write on an unrelated heap without contents failed as well.
Scratch `#print axioms` for the two guide theorems and the mixed
sequence reported only `propext`, `Classical.choice` and `Quot.sound`.

### Bound diagnostic

With `two : 1 < b.size` the second Boolean write initially reported
`missing index bound for the current write` at
`1 < (base.afterStore 1 true view b).size`. On exactly that goal
`simp only [Buffer.size_afterStore]` made no progress.
`rw [Buffer.size_afterStore]` followed by `exact two` worked in
both Boolean and Nat probes. The first version of the guide used the
equivalent view-length premise available through `right.size_eq`.
It does not precompute the updated array or its bound.

### Table decision

In a private copy of Table, exposing `have seen := s.contents` and
calling `heap_write h.write xs k v as final written obs` in place of
the existing destructuring of `s.contents.write_exists valid v` passed
the complete store and copy proofs with the same three axioms.
The proof still needs `valid` for the `put` equation and still proves
the value invariant separately. The additional cell update is unused
in this single transition. Keep Table unchanged.

## Array bounds on r77-step2

Restored `two : 1 < b.size` for the shifted Boolean writer. With no
intermediate size or length fact, `heap_write mid.write view 1 false`
now discharges the previously blocked
`1 < (base.afterStore 1 true view b).size`. Clearing `two` causes
that same operation to fail as required. The proof uses explicit
`Array.size_set` and `Buffer.size_afterStore` rewrites only after the
store, for the two final reads. The base bound remains on the base
length. The equations, offsets and final values are unchanged.

In locked slot 1 the final Windows guide was copied and compared before
appending scratch axiom queries. Both guide theorems and all refusal
checks passed without warnings. The mixed-kind scratch sequence and
private Table variant also passed again. Axiom checks for
`returnToFirst`, `shifted`, `mark`, `Seen.store` and `Seen.copy`
reported only `propext`, `Classical.choice` and `Quot.sound`.

## Same-view WP on r77-path

Added one independent program, `writeAndRead`, to the Store guide.
It takes the Boolean buffer, index and Boolean payload from distinct
entry variables. The successful path in `readBack` starts with only
contents and an array bound. One `source_path +access` constructs
the store and reads the same cell on its returned heap. The proof
checks the returned bit, the exact write equation ending at the
return state and the entire updated array. The only representation
change left to the author is rewriting `setIfInBounds` to `set`
using the supplied index bound.

The first scratch simplification left `CellTy.bool.toValue bit = bit`.
An explicit unfold in the simp list initially passed but was later
reported unused. Direct `rfl` passed in the final run. No `State.tail`
projection needed attention. The generated context included a write
on the original heap, updated contents on the new heap and the
successful load of the Boolean there.

The resumption control keeps the input facts paired until the sequence
has opened and the path has stopped at the store. A fresh attempt
fails there. After unpacking, removing either contents or the bound
still blocks the write, as does read-only mode. Restoring both and
resuming with `+access` proves the result on the actual successor.
A separate check on the same program supplies a successful equation
and `Heap.read_write written` without any contents or range hypothesis
and proves equality with that exact final heap.

The Windows guide matched the checked scratch copy before appending
axiom queries. Locked slot 1 compiled it without diagnostics. The
reports for `readBack`, `returnToFirst` and `shifted` each contained
only `propext`, `Classical.choice` and `Quot.sound`. The original
two guide proofs are unchanged.

# R108 Heap and option path projections

## Generator interface

Import `Complexity.Language.Verification.PathHeap`. Each theorem in
`Complexity.Language.PathEvidence` takes just the path proof `h`
explicitly. The generator can eliminate the following witnesses and
conjunctions in order. The last component is always the reached
`PathEvidence pg P` with the original call predicate.

| Rule | Witnesses | Equation at the current entry | Continuation entry |
| --- | --- | --- | --- |
| `h.alloc` | `ref heap` | `entry.heap.alloc length initial = (ref, heap)` | `State.cons ref ⟨entry.locals, heap⟩` |
| `h.consNode` | `ref heap` | `entry.heap.cons head tail = (ref, heap)` | `State.cons ref ⟨entry.locals, heap⟩` |
| `h.readNode` | `head tail` | `entry.heap.node? kind ref.object = some (head, tail)` | `State.cons (kind.toValue head, tail) entry` |
| `h.slice` | `view` | `buffer.slice offset length = .ok view` | `State.cons view entry` |
| `h.matchOption`, left | none | `value = none` | `entry` |
| `h.matchOption`, right | `payload` | `value = some payload` | `State.cons payload entry` |

The table abbreviates input operands by their values in `entry.locals`.
The stored initial cell and node head use `kind.ofValue`. The option
rule returns `(eq ∧ path) ∨ (∃ payload, eq ∧ path)`. Every new binding
projects the final state through `finish.tail` for both normal and
returning exits. The absent branch keeps both postconditions unchanged.

## Proof and boundaries

The two allocators return pairs. Their projections witness the
existentials by reflexivity, so the same coordinates work in both
`TotalWP` and `Along`. Lookup and slicing pass the success equation
from the corresponding `TotalWP` rule to `Along`. An option match
splits on the operand once and uses its equation to select both
proofs. This removes the need for a handler to recover witnesses from
the execution relation or transport call hypotheses separately.

A node read binds a single pair. A reference in its tail still needs
a validity proof before traversal. A successful slice establishes a
relative view and leaves its backing heap in place. Disjointness,
content preservation across writes, machine capacity, totality on a
domain and costs remain separate obligations.

## Private verification

In WSL, slot 2 checked the Windows source over stdin with
`LEAN_NUM_THREADS=2` and `flock /tmp/ci107-2 lake env lean -j2 --stdin`.
The standalone module passed with only its declared import. A second
check with `Complexity.Language.Syntax.Induction` also imported passed
with these private clients.

* Allocation, slicing and a call yielded the call equation and child
  predicate at the same allocated heap with both handles in scope.
  The normal postcondition used the heap returned by the call.
* Construction, lookup, tail projection and option matching recovered
  the original optional tail using `Heap.node?_cons_new`. The absent
  branch skipped and the present branch returned the payload. Both
  postconditions observed the new heap.
* Five `fail_if_success` checks rejected using the old heap for the
  child predicate or node lookup, changing the slice length, and using
  either option equation for the opposite case. Two further proofs
  excluded successful path evidence after a missing node or failed slice.

`#print axioms` on all five rules and four client theorems reported
only `propext`, `Classical.choice` and `Quot.sound`. These checks cover
the projection API.

## Generated induction clients

[HeapInduction.lean](../../../Examples/Language/HeapInduction.lean)
declares both actions together with plain `source_program Storage where`.
The proofs use the generated names directly in `induction success using`.
They have no local execution relation, custom induction theorem or
action alias.

* `putLast` allocates an array of length `i + 1`, writes through a
  one-cell slice at offset `i`, then reads index `i` through the parent.
  The proof uses `Buffer.slice_bounds` to identify the two absolute
  locations. The allocation equation locates the write beyond the old
  object prefix. This proves the read returns the stored value and
  every old object retains its exact contents.
* `copy` matches an optional node, reads its fields, recursively copies
  the tail and constructs a node on the returned heap. A single motive
  relates both roots to one finite list, preserves the initial object
  prefix and counts exactly one appended object per element. The
  successful execution itself witnesses a finite input chain. The
  author composes the prefix facts and proves the list and size
  equations. The generated cases supply the selected payload, lookup,
  child call, induction hypothesis and allocation at the child exit.
  The empty branch has no child.

The object count measures source heap growth. Neither proof supplies a
termination argument on arbitrary inputs, word ranges or a RAM bound.

## Generated client checks

The Windows client passed as written over WSL stdin under the same
slot 2 lock. Both generated eliminators and both application theorems
reported only `propext`, `Classical.choice` and `Quot.sound`.

A private follow-up checked the two generated types and used a second
motive for each action. The array handler contained four operation
equations in order. The two copy handlers contained zero and one child
hypotheses respectively. Both signatures exposed ordinary parameters
and heap observations without environment projections. Seven
`fail_if_success` checks rejected these substitutions, each paired
with an accepted use at the correct coordinates.

* Use the pre-write heap for the load, the pre-allocation heap for
  the write, or zero for the arbitrary slice offset.
* Replace the present option equation by absence, call on the original
  root instead of its tail, apply the child prefix proof to the final
  heap, or allocate on the original heap instead of the child exit.

The first exploratory header `(i x : Nat)` was rejected at the second
identifier by the source parser. Separate binders `(i : Nat) (x : Nat)`
work directly. Neither action showed a generator failure. Shared
builds and downstream import checks remain with the coordinator.

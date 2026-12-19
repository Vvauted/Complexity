# R33 client · Growing a shared list across preloaded invocations

## Design and division of work

Use the existing generated `NativeConstruction.Source.prepend` wrapper and
`LinkedList.prepend_execute`. The wrapper calls the constructor. A request is
a natural head, and the model records values, optional root, object count and
word cursor. Each new root names the old object count. Advancing that count by
one and the cursor by three distinguishes logical identity from physical space.
The initial tail may already be shared. For example, requests `[a, b]` produce
`b :: a :: values` and consume six more arena words.

The planning reference is 25% heap and frame, 25% evidence reuse, 20% calls,
15% control flow, 10% bounds and 5% diagnostics and documentation. This client
concentrates on the first three because the real return must both represent the
new list and support another launch. The trace, induction and footprint authors
own the corresponding generic rules. The application owns the plan, invariant,
admission predicate, single operation and their composition here.

## Proof effort and boundaries

* A single `prepend_execute` already gives exact steps, fresh root, represented
  result, heap extension, old tail retention and the new cursor. A fixed-placement
  history cannot generally carry this growing arena. The persistent session
  protocol would require an initializer and state/reply interface for this wrapper.
* One public operation adapter (`push`), zero private adapters. The author
  constructs the two argument fit and rootedness proofs, uses capacity and the
  actual arena, transports the space premise via cursor equality, reconciles
  the returned identifier using object count, rewrites representation, applies
  `Heap.cons_size`, transports the new cursor and weakens the exact cost.
* The batch proof uses `run_bound` and `charges_const`, erases with `Run.source`
  and applies `Run.heapAccesses_card_le` with frame monotonicity. No local
  schedule induction, placement reconstruction, instruction arithmetic, union
  cardinality proof or nested constructor proof. The public result exposes the
  folded model. It does not separately package all historical tail observations.
* The caller supplies a represented initial state with matching coordinates,
  program capacity and `Legal` at successive models. No proposed step budget is
  needed. The preloaded schedule excludes loading, argument forwarding, driver
  and I/O. Two admitted frames bound stack reservation. Distinct words touched
  include transient accesses and give no peak live-object count.

## Checks

The first sandboxed WSL invocation failed with `E_ACCESSDENIED`. The authorized
retry used the private r33-client cache with `LEAN_NUM_THREADS=1`, the pinned
Lake search path and the shared build lock. Direct `lean -j2 -o` checks passed
in order for Series, Amortized, Space and Examples.Language.ArenaSeries. The
complete client passed on its first Lean attempt. No full build was run.
The following separate locked stdin check passed. Both theorems depend only
on `propext`, `Classical.choice` and `Quot.sound`. The first request fails at
the width boundary. With room for one node the singleton is legal and the
two-request schedule fails at its second allocation. These are admission
checks, independent of the additional capacity and representation premises.

```lean
import Examples.Language.ArenaSeries
open Complexity.Language.Examples.LinkedList.Batch
#print axioms push
#print axioms execute
example (w limit : Nat) (m : Model) :
    ¬ plan.Legal (allowed w limit) m [2 ^ w] :=
  fun h => (Nat.lt_irrefl _) h.1.1
example (w : Nat) (m : Model) :
    plan.Legal (allowed w (m.cursor + 3)) m [0] :=
  ⟨⟨Nat.two_pow_pos _, le_rfl⟩, trivial⟩
example (w : Nat) (m : Model) :
    ¬ plan.Legal (allowed w (m.cursor + 3)) m [0, 0] := by
  intro h
  have space : m.cursor + 3 + 3 ≤ m.cursor + 3 := h.2.1.2
  omega
```

A useful next improvement would derive argument fit and rootedness from a
represented typed argument tuple plus scalar width facts. Another would expose
a schedule admission lemma from total free words and pointwise payload bounds.

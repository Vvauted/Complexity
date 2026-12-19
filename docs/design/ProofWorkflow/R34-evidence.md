# R34 evidence from heap observations

## Scope and inventory

The evidence author owns projections from successful operations. The coordinator
owns launch automation and the other authors check consumers and boundaries.
This part targets reuse of facts at call entry and heap safety in the
25/25/20/15/10/5 planning split. No time allocation was measured.

The core already has `Heap.read_eq_ok_iff` and `Heap.write_eq_ok_iff`.
Each exposes an array, typed lookup, extent, index bound and operation-specific
equality. `Heap.contents_of_read` recovers a full view when needed.
`Buffer.Contents.valid` and `Buffer.Valid.rooted` handle existing observations.
`Heap.object_lt_size` and `Heap.node_lt_size` give slot bounds, the latter
for a decomposed pair. `NodeRef.Contents.root_lt_size` in `Heap/Node.lean` handles
a present list root. Keep existing shape transport via `Buffer.Valid.mono`,
`Buffer.Rooted.mono` and `NodeRef.Rooted.mono`.

## Direct API

Import `Complexity.Language.Rooted.Observation` and open `Complexity.Language`.
All arguments other than the observation are implicit.

| Theorem | Input | Result |
| --- | --- | --- |
| `Buffer.valid_of_read` | `h.read b i = .ok v` | `b.Valid h` |
| `Buffer.valid_of_write` | `h.write b i v = .ok h'` | `b.Valid h` |
| `NodeRef.rooted_of_node?` | `h.node? τ p.object = some payload` | `p.Rooted h` |

The author can skip unpacking the array witness and rebuilding validity, or
splitting an opaque payload of type `CellValue τ × Option (NodeRef τ)`.
No private adapter is required. Use `.rooted` on validity, and `.write w`
on input validity to cross the actual write. Neither step frames contents.
Callers still supply the successful observation, heap relation when changing
heaps, and any range, capacity, separation or link conditions. No cost or
termination claim follows.

## Reproduction

In the designated private WSL cache, after copying the module with
`rsync -aR`, run the following with the Lean block below as standard input
to the second Lean command.

```sh
export LEAN_NUM_THREADS=1 LEAN_PATH="$(lake env printenv LEAN_PATH)"
m=Complexity/Language/Rooted/Observation
mkdir -p .lake/build/lib/lean/Complexity/Language/Rooted
flock "$HOME/.complexity-loop-build.lock" lean -j2 -o ".lake/build/lib/lean/$m.olean" "$m.lean"
flock "$HOME/.complexity-loop-build.lock" lean -j2 --stdin
```

```lean
import Complexity.Language.Rooted.Observation
open Complexity.Language

#print axioms Buffer.valid_of_read
#print axioms Buffer.valid_of_write
#print axioms NodeRef.rooted_of_node?

example {τ : CellTy} {h : Heap} {b : Buffer τ} {i : Nat} {v : CellValue τ}
    (r : h.read b i = .ok v) : b.Rooted h :=
  (Buffer.valid_of_read r).rooted

example {τ : CellTy} {h finish : Heap} {b : Buffer τ} {i : Nat} {v : CellValue τ}
    (w : h.write b i v = .ok finish) : b.Rooted finish :=
  ((Buffer.valid_of_write w).write w).rooted

example {τ : CellTy} {h : Heap} {p : NodeRef τ} {x : CellValue τ}
    {t : Option (NodeRef τ)} (f : h.node? τ p.object = some (x, t)) :
    p.Rooted h := NodeRef.rooted_of_node? f

def one : Heap := ⟨#[.buffer .nat #[7]]⟩
def past : Buffer .nat := ⟨0, 1, 1⟩
def ptr : NodeRef .nat := ⟨0⟩

theorem badOffset : past.Rooted one ∧ 0 < past.length ∧ ¬ past.Valid one ∧
    one.read past 0 = .error .invalidView := by
  refine ⟨Nat.zero_lt_one, Nat.zero_lt_one, ?_, rfl⟩
  rintro ⟨a, lookup, extent⟩
  have eq : some (#[7] : Array Nat) = some a := lookup
  cases Option.some.inj eq
  exact Nat.not_succ_le_self 1 extent

theorem badPointer : ptr.Rooted one ∧ one.node? .nat ptr.object = none :=
  ⟨Nat.zero_lt_one, rfl⟩

#print axioms badOffset
#print axioms badPointer
```

## Results and limits

The sandbox denied WSL startup. The authorized WSL retry compiled the module
and the separate stdin probe exited successfully under the shared lock.
All three generic uses elaborated. The offset control proves invalidity and
an actual `.invalidView` despite a rooted handle and legal local index.
The pointer control proves a typed node miss at an existing array slot.
Both controls stayed in scratch.

| Checked declaration | `#print axioms` |
| --- | --- |
| `Buffer.valid_of_read`, `Buffer.valid_of_write`, `badOffset` | `propext`, `Quot.sound` |
| `NodeRef.rooted_of_node?` | `propext`, `Classical.choice`, `Quot.sound` |
| `badPointer` | `propext` |

Only the focused module and scratch probes were checked here. A useful next
integration check is whether one successful write discharges both input and
output roots while leaving preservation of a different view's contents open
until a frame proof is available.

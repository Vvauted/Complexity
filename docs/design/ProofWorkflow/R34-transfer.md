# R34 B independent transfer

## Fixed public baseline

Check the input heap of a successful Boolean store alongside a natural
node with a nonempty link. Querying the predecessor cannot certify the
successor. The extra premise in `successor` is deliberately visible.

```lean
import Complexity.Computability.Ram.Compiler.Language.Arena.LaunchInputs

open Complexity.Language Ram.LanguageCompiler

namespace Transfer34
variable (h out : Heap) (b : Buffer .bool) (i : Nat) (flag : Bool)
    (r next : NodeRef .nat) (n w : Nat)

def args (b : Buffer .bool) (r : NodeRef .nat) :
    Env [.node .nat, .buffer .bool] :=
  Env.cons r (Env.cons b Env.empty)

theorem roots (put : h.write b i flag = .ok out)
    (hit : h.node? .nat r.object = some (n, some next)) :
    (args b r).Rooted h := by
  apply Env.Rooted.cons (τ := .node .nat)
  · apply Env.Rooted.cons (τ := .buffer .bool)
    · exact Env.Rooted.empty h
    · exact (Buffer.valid_of_write put).rooted
  · exact NodeRef.rooted_of_node? (ref := r) hit

theorem ranges (small : b.length < 2 ^ w) : EnvFits w (args b r) := by
  apply EnvFits.cons (τ := .node .nat)
  · apply EnvFits.cons (τ := .buffer .bool)
    · exact EnvFits.empty w
    · exact small
  · trivial

theorem successor (hit : h.node? .nat r.object = some (n, some next))
    (present : next.Rooted h) :
    ValueRooted h (τ := .node .nat) next := by
  exact present

theorem dangling :
    let heap : Heap := ⟨#[.node .nat 8 (some ⟨1⟩)]⟩
    heap.node? .nat 0 = some (8, some ⟨1⟩) ∧
      ¬ ValueRooted heap (τ := .node .nat) ⟨1⟩ := by
  exact ⟨rfl, fun bad => Nat.lt_irrefl 1 bad⟩

end Transfer34
```

## Frozen replay

```lean
import Complexity.Computability.Ram.Compiler.Language.Arena.LaunchInputs

open Complexity.Language Ram.LanguageCompiler

namespace Transfer34
variable (h out : Heap) (b : Buffer .bool) (i : Nat) (flag : Bool)
    (r next : NodeRef .nat) (n w : Nat)

def args (b : Buffer .bool) (r : NodeRef .nat) :
    Env [.node .nat, .buffer .bool] :=
  Env.cons r (Env.cons b Env.empty)

theorem roots (put : h.write b i flag = .ok out)
    (hit : h.node? .nat r.object = some (n, some next)) :
    (args b r).Rooted h := by
  arena_launch

theorem ranges (small : b.length < 2 ^ w) : EnvFits w (args b r) := by
  arena_launch

theorem successor (hit : h.node? .nat r.object = some (n, some next))
    (present : next.Rooted h) :
    ValueRooted h (τ := .node .nat) next := by
  arena_launch

theorem dangling :
    let heap : Heap := ⟨#[.node .nat 8 (some ⟨1⟩)]⟩
    heap.node? .nat 0 = some (8, some ⟨1⟩) ∧
      ¬ ValueRooted heap (τ := .node .nat) ⟨1⟩ := by
  exact ⟨rfl, fun bad => Nat.lt_irrefl 1 bad⟩

end Transfer34
```

## Separate audit files

```lean
import TransferBase
#print axioms Transfer34.roots
#print axioms Transfer34.ranges
#print axioms Transfer34.successor
#print axioms Transfer34.dangling
```

```lean
import TransferReplay
#print axioms Transfer34.roots
#print axioms Transfer34.ranges
#print axioms Transfer34.successor
#print axioms Transfer34.dangling
```

## Controls and results

The exact source of `TransferMissing.lean` is the replay with just these
two insertions, immediately before the respective tactic calls.

```diff
@@
 theorem ranges (small : b.length < 2 ^ w) : EnvFits w (args b r) := by
+  clear small
   arena_launch
@@
      ValueRooted h (τ := .node .nat) next := by
+  clear present
   arena_launch
```

WSL used the private r34-transfer cache refreshed from driver34b after
fixing the baseline. Each block ran separately under the shared second
lock with the pinned Lake environment, one Lean thread and direct
`lean -j2 -o .lake/build/lib/lean/<name>.olean <name>.lean`.
TransferBase, TransferReplay, BaseAudit and ReplayAudit passed in that
order. Both positive modules warned about the unused `hit` in
`successor`. An initial malformed shell extraction of the negative
control was discarded. The corrected TransferMissing exited 1 with
exactly these two unsolved goals.

```text
TransferMissing.lean:18:68: error: unsolved goals
case fits.fitsValue
b : Buffer CellTy.bool
r : NodeRef CellTy.nat
w : ℕ
⊢ b.length < 2 ^ w
TransferMissing.lean:24:44: error: unsolved goals
h : Heap
r next : NodeRef CellTy.nat
n : ℕ
hit : h.node? CellTy.nat r.object = some (n, some next)
inputFact✝ : r.Rooted h
⊢ next.Rooted h
```

Both independent audits returned the same dependencies.

| Declaration | BaseAudit | ReplayAudit |
| --- | --- | --- |
| roots | propext, Classical.choice, Quot.sound | propext, Classical.choice, Quot.sound |
| ranges | propext | propext |
| successor | propext | propext |
| dangling | propext | propext |

Against the explicit constructor baseline, proof lines after `by` went
from five to one each for roots and ranges. The author no longer applies
the two observation lemmas, projects validity to a root, assembles the
environment proofs or selects the trivial node range. No proof adapter
was added. The same `args` definition specifies the input order in both
files. The successor and counterexample each stayed at one line.
The lookup can succeed at slot zero with a dangling link to slot one.
A caller still supplies the successful operations, the buffer length
bound and independent evidence for a carried successor.

This checks launch components at the input heap only. It establishes
neither a full launch nor output contents, placement, capacity, termination
or cost. A useful next check would pass the successor after the store,
using an actual second lookup and a proved heap transition. This targets
the evidence reuse and call entry priorities of the 25/25/20/15/10/5 plan.

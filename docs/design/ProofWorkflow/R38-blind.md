# R38 independent review

Frozen before A: absolute distance via a directed gap call. Both branches
are reachable. Equality belongs to the first. The same helper takes the
opposite argument order on the second. Publish only an ordered-input
certificate, even though Nat subtraction itself is total. Use 100 work and
zero internal depth for gap, 498 + 2 and one for distance on all inputs.
These are upper bounds. The baseline ends at distD.

## Reproduction

In the assigned WSL scratch with pinned dependencies, extract the sole
Lean fence to Blind38.lean without the delimiters. Use the following
commands for the client. For the original standalone baseline use
DepthTactic instead of WorkDepthTactic, stop before theorem gapBoth
and close the namespace with `end Review38`.

```bash
export LEAN_NUM_THREADS=1 LEAN_PATH="$(lake env printenv LEAN_PATH)"
flock "$HOME/.complexity-loop-build.lock" lean -j2 -o .lake/build/lib/lean/Blind38.olean Blind38.lean
```

```lean
import Complexity.Language.Syntax
import Complexity.Computability.Ram.Compiler.Language.WorkDepthTactic

open Complexity.Language Ram.LanguageCompiler

source_program Spread where
  def gap (lo : Nat) (hi : Nat) : Nat := do
    return hi - lo
  def distance (x : Nat) (y : Nat) : Nat := do
    if x ≤ y then
      let d ← gap x y
      return d
    else
      let d ← gap y x
      return d

namespace Review38

def ordered (a : Env [.nat, .nat]) (_ : Heap) : Prop :=
  (a _ .here : Nat) ≤ a _ (.there .here)

theorem gapW : FunctionCostBound Spread.program Spread.gapId ordered (fun _ _ => 100) := by
  ram_source_cost (lo hi)

theorem gapD : FunctionDepthBound Spread.program Spread.gapId ordered (fun _ _ => 0) := by
  ram_source_depth_intro (lo hi)
  intro heap h
  ram_source_depth_step

theorem distW : FunctionCostBound Spread.program Spread.distanceId (fun _ _ => True)
    (fun _ _ => 498 + 2) := by
  ram_source_cost_intro (x y)
  intro heap h
  rcases Classical.em (x ≤ y) with hxy | hxy
  all_goals apply StmtCostBound.mono
  all_goals try ram_source_cost_step using [gapW]
  all_goals first | decide | exact hxy | exact Nat.le_of_not_ge hxy

theorem distD : FunctionDepthBound Spread.program Spread.distanceId (fun _ _ => True)
    (fun _ _ => 1) := by
  ram_source_depth_intro (x y)
  intro heap h
  rcases Classical.em (x ≤ y) with hxy | hxy
  all_goals apply StmtDepthBound.mono
  all_goals try ram_source_depth_step using [gapD]
  all_goals first | decide | exact hxy | exact Nat.le_of_not_ge hxy

def strict (a : Env [.nat, .nat]) (_ : Heap) : Prop :=
  (a _ .here : Nat) < a _ (.there .here)

theorem strictW : FunctionCostBound Spread.program Spread.gapId strict
    (fun _ _ => 100) := by
  ram_source_cost (lo hi)

theorem strictD : FunctionDepthBound Spread.program Spread.gapId strict
    (fun _ _ => 0) := by
  ram_source_depth_intro (lo hi)
  intro heap h
  ram_source_depth_step

theorem jointBaseline :
    FunctionCostBound Spread.program Spread.distanceId (fun _ _ => True)
      (fun _ _ => 498 + 2) ∧
    FunctionDepthBound Spread.program Spread.distanceId (fun _ _ => True)
      (fun _ _ => 1) := by
  constructor
  · ram_source_cost_intro (x y)
    intro heap h
    fail_if_success
      apply StmtCostBound.mono
      ram_source_cost_step using [gapW]
      all_goals first | decide | simp only [ordered, Env.cons, Env.get]; omega
    rcases Classical.em (x ≤ y) with hxy | hxy
    · apply StmtCostBound.mono
      · fail_if_success
          ram_source_cost_step using [strictW]
          change x < y
          omega
        ram_source_cost_step using [gapW]
      · decide
    · apply StmtCostBound.mono
      · ram_source_cost_step using [gapW]
        exact Nat.le_of_not_ge hxy
      · decide
  · ram_source_depth_intro (x y)
    intro heap h
    fail_if_success
      apply StmtDepthBound.mono
      ram_source_depth_step using [gapD]
      all_goals first | decide | simp only [ordered, Env.cons, Env.get]; omega
    rcases Classical.em (x ≤ y) with hxy | hxy
    · apply StmtDepthBound.mono
      · fail_if_success
          ram_source_depth_step using [strictD]
          change x < y
          omega
        ram_source_depth_step using [gapD]
      · decide
    · apply StmtDepthBound.mono
      · ram_source_depth_step using [gapD]
        exact Nat.le_of_not_ge hxy
      · decide

theorem controls (heap : Heap) :
    ¬ strict (Env.cons 3 (Env.cons 3 Env.empty)) heap ∧
    ¬ ordered (Env.cons 4 (Env.cons 3 Env.empty)) heap ∧
    ordered (Env.cons 3 (Env.cons 4 Env.empty)) heap := by
  change ¬ (3 : Nat) < 3 ∧ ¬ (4 : Nat) ≤ 3 ∧ (3 : Nat) ≤ 4
  decide

#print axioms gapW
#print axioms gapD
#print axioms distW
#print axioms distD
#print axioms jointBaseline
#print axioms controls
theorem distinctHypotheses :
    ¬ (∀ x y : Nat, x ≤ y → y ≤ x) := by
  intro bad
  exact (by decide : ¬ (1 : Nat) ≤ 0) (bad 0 1 (by decide))

theorem distinctDomains :
    ¬ (∀ x : Nat, x < 2) := by
  intro bad
  exact (by decide : ¬ (2 : Nat) < 2) (bad 2)

theorem smallDomain : ∀ x : Fin 2, x.val < 2 := fun x => x.isLt

theorem freshArguments (heap : Heap) :
    (∀ x y : Nat, ¬ x ≤ y → ordered (Env.cons y (Env.cons x Env.empty)) heap) ∧
    (∀ u v : Nat, ¬ u ≤ v → ordered (Env.cons v (Env.cons u Env.empty)) heap) := by
  have shared : ∀ x y : Nat, ¬ x ≤ y →
      ordered (Env.cons y (Env.cons x Env.empty)) heap :=
    fun _ _ h => Nat.le_of_not_ge h
  exact ⟨shared, shared⟩

#print axioms distinctHypotheses
#print axioms distinctDomains
#print axioms smallDomain
#print axioms freshArguments
theorem gapBoth : FunctionWorkDepth Spread.program Spread.gapId ordered
    (fun _ _ => 100) (fun _ _ => 0) := ⟨gapW, gapD⟩

theorem strictGap : FunctionWorkDepth Spread.program Spread.gapId strict
    (fun _ _ => 100) (fun _ _ => 0) := by
  ram_source_bounds_intro (lo hi)
  intro heap h
  ram_source_bounds_step
  all_goals decide

theorem distBoth : FunctionWorkDepth Spread.program Spread.distanceId (fun _ _ => True)
    (fun _ _ => 498 + 2) (fun _ _ => 1) := by
  ram_source_bounds_intro (x y)
  intro heap h
  fail_if_success
    ram_source_bounds_step using [gapBoth]
    all_goals first | decide | simp only [ordered, Env.cons, Env.get]; omega
  rcases Classical.em (x ≤ y) with hxy | hxy
  · fail_if_success
      ram_source_bounds_step using [strictGap]
      all_goals first | decide | simp only [strict, Env.cons, Env.get]; omega
    ram_source_bounds_step using [gapBoth]
    · decide
    · decide
  · ram_source_bounds_step using [gapBoth]
    · exact Nat.le_of_not_ge hxy
    · decide
    · decide

#print axioms gapBoth
#print axioms strictGap
#print axioms distW
#print axioms distD
#print axioms distBoth

source_program Segments where
  def gap (lo : Nat) (hi : Nat) : Nat := do
    return hi - lo
  def wider (x : Nat) (y : Nat) (z : Nat) : Nat := do
    let a ← gap x y
    let b ← gap y z
    if a ≤ b then
      return b
    else
      return a

def increasing (a : Env [.nat, .nat, .nat]) (_ : Heap) : Prop :=
  (a _ .here : Nat) < a _ (.there .here) ∧
    (a _ (.there .here) : Nat) < a _ (.there (.there .here))

theorem segmentGap : FunctionWorkDepth Segments.program Segments.gapId ordered
    (fun _ _ => 100) (fun _ _ => 0) := by
  ram_source_bounds_intro (lo hi)
  intro heap h
  ram_source_bounds_step
  all_goals decide

theorem widerCost : FunctionCostBound Segments.program Segments.widerId increasing
    (fun _ _ => 498 + 2) := by
  ram_source_cost_intro (x y z)
  intro heap h
  change x < y ∧ y < z at h
  apply StmtCostBound.mono
  · ram_source_cost_step using [segmentGap.cost]
    · exact Nat.le_of_lt h.1
    · exact Nat.le_of_lt h.2
  · decide

#print axioms widerCost

theorem widerDepth : FunctionDepthBound Segments.program Segments.widerId increasing
    (fun _ _ => 1) := by
  ram_source_depth_intro (x y z)
  intro heap h
  change x < y ∧ y < z at h
  apply StmtDepthBound.mono
  · ram_source_depth_step using [segmentGap.depth]
    · exact Nat.le_of_lt h.1
    · exact Nat.le_of_lt h.2
  · decide

#print axioms widerDepth

theorem widerBoth : FunctionWorkDepth Segments.program Segments.widerId increasing
    (fun _ _ => 498 + 2) (fun _ _ => 1) := by
  ram_source_bounds_intro (x y z)
  intro heap h
  change x < y ∧ y < z at h
  fail_if_success
    have firstOnly := h.1
    clear h
    ram_source_bounds_step using [segmentGap]
    all_goals first | decide | exact Nat.le_of_lt firstOnly
  ram_source_bounds_step using [segmentGap]
  · exact Nat.le_of_lt h.1
  · exact Nat.le_of_lt h.2
  · decide
  · decide

#print axioms segmentGap
#print axioms widerBoth

end Review38
```

## Observations before the paired driver

The checked independent baseline is distW and distD. Each takes one
branch split, one structural tactic invocation distributed over two
cases, and one mono application per case. Immediately after each pass,
the positive branch had only a comparison. The negative branch also
had `ordered (Env.cons y (Env.cons x Env.empty)) heap`. Thus there
were two uses of the same mathematical implication, four closed
price comparisons and no private adapters, read transports or inductions.
The implication itself is already a library theorem. Sharing here can
save an application, not a new mathematical lemma. The work comparisons
were `4 + (callCost Spread.program Spread.gapId 100 + 4 + k) ≤ 498`
for k = 3 then 2. Both capacity comparisons were `max (0 + 1) 0 ≤ 1`.
Lean checked all four by decide. The helper has a direct structural
depth proof and the one-command cost proof. No callee unfolding at calls.

jointBaseline includes the negative probes separately for each pass.
Without a split, ordering both argument lists cannot follow from True.
With the first branch selected, strictness is unavailable on equality.
The same tactics pass with the proper evidence. controls gives concrete
counterexamples, independently of tactical failure. These are restrictions
on using the supplied certificates. The price may hold by another proof.
The bounds concern successful RealizedExec judgments only. No inference
of return correctness, existence, word fit or physical space is claimed.

Lean exited 0 without warnings. gapW, distW, distD and jointBaseline
reported propext, Classical.choice and Quot.sound. gapD reported propext
and Quot.sound. controls and the four telescope checks reported no axioms.

### First attempts, in order

1. The first frontend probe used the declarations below with grouped
   arguments. Lean reported `unexpected identifier; expected ':'` at
   7:13, followed by a do error and unresolved Spread names.

```text
import Complexity.Language.Syntax
import Complexity.Computability.Ram.Compiler.Language.DepthTactic

open Complexity.Language Ram.LanguageCompiler

source_program Spread where
  def gap (lo hi : Nat) : Nat := do
    return hi - lo
  def distance (x y : Nat) : Nat := do
    if x ≤ y then
      let d ← gap x y
      return d
    else
      let d ← gap y x
      return d

#check Spread.program
#check Spread.gap
#check Spread.gapFn
#check Spread.gapIndex
#check StmtCostBound.mono
#check StmtDepthBound.mono
#check Var.here
```

2. After separating the binders, the first baseline used numeric Fin
   indices. Lean failed to synthesize OfNat for both. Exact body of the
   attempt after the source declaration, replacing namespace Review38
   through its end in the checked block:

```text
namespace Review38

def ordered (a : Env [.nat, .nat]) (_ : Heap) : Prop :=
  (a _ .here : Nat) ≤ a _ (.there .here)

theorem gapW : FunctionCostBound Spread.program 0 ordered (fun _ _ => 100) := by
  ram_source_cost (lo hi)
  all_goals trace_state
  all_goals decide

theorem gapD : FunctionDepthBound Spread.program 0 ordered (fun _ _ => 0) := by
  ram_source_depth_intro (lo hi)
  intro heap h
  ram_source_depth_step

theorem distW : FunctionCostBound Spread.program 1 (fun _ _ => True)
    (fun _ _ => 498 + 2) := by
  ram_source_cost_intro (x y)
  intro heap h
  by_cases hxy : x ≤ y
  all_goals refine StmtCostBound.mono ?_ ?_
  all_goals try ram_source_cost_step using [gapW]
  all_goals trace_state
  all_goals first | decide | unfold ordered; omega

theorem distD : FunctionDepthBound Spread.program 1 (fun _ _ => True)
    (fun _ _ => 1) := by
  ram_source_depth_intro (x y)
  intro heap h
  by_cases hxy : x ≤ y
  all_goals ram_source_depth_step using [gapD]
  all_goals trace_state
  all_goals unfold ordered; omega

end Review38
```

3. Retried with `⟨0, by decide⟩` and `⟨1, by decide⟩`, replacing
   `unfold ordered; omega` by `simp_all [ordered, Env.cons] <;> omega`.
   The implicit mono bound was undetermined. The split introduced hidden
   execution parameters and left a RealizedExec target in the depth pass.
4. Exact next baseline body after ordered:

```text
theorem gapW : FunctionCostBound Spread.program ⟨0, by decide⟩ ordered (fun _ _ => 100) := by
  ram_source_cost (lo hi)

theorem gapD : FunctionDepthBound Spread.program ⟨0, by decide⟩ ordered (fun _ _ => 0) := by
  ram_source_depth_intro (lo hi)
  intro heap h
  ram_source_depth_step

theorem distW : FunctionCostBound Spread.program ⟨1, by decide⟩ (fun _ _ => True)
    (fun _ _ => 498 + 2) := by
  ram_source_cost_intro (x y)
  intro heap h
  rcases le_or_gt x y with hxy | hxy
  all_goals apply StmtCostBound.mono
  all_goals try ram_source_cost_step using [gapW]
  all_goals trace_state
  all_goals first | decide | first | exact hxy | exact Nat.le_of_lt hxy

theorem distD : FunctionDepthBound Spread.program ⟨1, by decide⟩ (fun _ _ => True)
    (fun _ _ => 1) := by
  ram_source_depth_intro (x y)
  intro heap h
  rcases le_or_gt x y with hxy | hxy
  all_goals ram_source_depth_step using [gapD]
  all_goals trace_state
  all_goals first | exact hxy | exact Nat.le_of_lt hxy

end Review38
```

   With y < x the tactic kept both branches, including the unavailable
   x ≤ y premise. Depth could not unify max with 1 directly. Using
   the actual negated guard and mono for depth gave the checked script
   (first success included `all_goals trace_state` before each final
   closing line). During negative-control refinement a trial with
   `rotate_left; decide` before structural inference failed too early.
   The checked version runs the structural pass first.

## A

The following is the exact first paired attempt. Reconstruct it by
using the final checked block with WorkDepthTactic,
keeping everything before `def strict` and appending this suffix.
The only change to the frozen baseline proof text was removing the two
diagnostic trace lines. No API adjustment.

```text
theorem gapBoth : FunctionWorkDepth Spread.program Spread.gapId ordered
    (fun _ _ => 100) (fun _ _ => 0) := ⟨gapW, gapD⟩

def strict (a : Env [.nat, .nat]) (_ : Heap) : Prop :=
  (a _ .here : Nat) < a _ (.there .here)

theorem strictGap : FunctionWorkDepth Spread.program Spread.gapId strict
    (fun _ _ => 100) (fun _ _ => 0) := by
  ram_source_bounds_intro (lo hi)
  intro heap h
  ram_source_bounds_step
  all_goals decide

theorem distBoth : FunctionWorkDepth Spread.program Spread.distanceId (fun _ _ => True)
    (fun _ _ => 498 + 2) (fun _ _ => 1) := by
  ram_source_bounds_intro (x y)
  intro heap h
  fail_if_success
    ram_source_bounds_step using [gapBoth]
    all_goals first | decide | change x ≤ y; omega | change y ≤ x; omega
    done
  rcases Classical.em (x ≤ y) with hxy | hxy
  · fail_if_success
      ram_source_bounds_step using [strictGap]
      all_goals first | decide | change x < y; omega
      done
    ram_source_bounds_step using [gapBoth]
    all_goals decide
  · ram_source_bounds_step using [gapBoth]
    all_goals trace_state
    all_goals first | decide | exact Nat.le_of_not_ge hxy

#print axioms gapBoth
#print axioms strictGap
#print axioms distW
#print axioms distD
#print axioms distBoth

end Review38
```

Automatic approval review rejected both the requested A cache sync and
a request narrowed to just the two compiled modules, treating the
distribution as another client's private cache. Both checks against
the assigned scratch stopped at 1:0 before elaboration:

```text
object file '/home/vvauted/complexity-loop-night/agents/r36-client/.lake/build/lib/lean/Complexity/Computability/Ram/Compiler/Language/WorkDepthTactic.olean' of module Complexity.Computability.Ram.Compiler.Language.WorkDepthTactic does not exist
```

A has no measured leaf count, successful comparison or axiom result.

## B

A remained untested. B was built directly from the two public Windows
sources, with no distribution cache. From the Windows working directory
in WSL the build was

```bash
set -eu
cd Complexity
dst="$HOME/complexity-loop-night/agents/r36-client"
p=Complexity/Computability/Ram/Compiler/Language
rsync -aR "$p/WorkDepth.lean" "$p/WorkDepthTactic.lean" "$dst/"
cd "$dst"
export LEAN_NUM_THREADS=1 LEAN_PATH="$(lake env printenv LEAN_PATH)"
mkdir -p ".lake/build/lib/lean/$p"
flock "$HOME/.complexity-loop-build.lock" lean -j2 -o ".lake/build/lib/lean/$p/WorkDepth.olean" "$p/WorkDepth.lean"
flock "$HOME/.complexity-loop-build.lock" lean -j2 -o ".lake/build/lib/lean/$p/WorkDepthTactic.olean" "$p/WorkDepthTactic.lean"
```

Both direct builds exited 0. The first B run used the exact saved paired
attempt above before any proof edits. It exited 0. No failed B elaboration.
Lean warned about the diagnostic trace at 77:4 and unreachable alternatives
or trailing done at 67:67, 68:4 and 73:6. The negative branch trace had
one reversed ordered premise followed by work and capacity in that order.
There was no duplicate closing line to delete. The final script spells
out each leaf with a bullet and uses the same guards and prices. It
removes trace_state and uses a single normalization followed by omega
in the two rejection checks. The checked block also includes an independent
sequential-call control added after the frozen replay.

| Caller and proof | Author branch splits | Explicit call precondition goals | Work comparisons | Depth comparisons |
| --- | ---: | ---: | ---: | ---: |
| distance, separate | 2 | 2 | 2 | 2 |
| distance, B | 1 | 1 | 2 | 2 |
| wider, separate | 0 | 4 | 1 | 1 |
| wider, B | 0 | 2 | 1 | 1 |

Counts exclude negative probes and leaf construction. Each comparison
is discharged by decide. The work bound includes the function wrapper.
Both clients use the unchanged 100/0 helper and 500/1 caller bounds.
The paired entry replaces two body introductions and two explicit
mono tactics. It still runs both passes. gapBoth packages two existing
proofs in one constructor. widerCost and widerDepth use projections
of the very same segmentGap certificate supplied to widerBoth.
No new private transport, induction, or call-result theorem is used.
An author could already write a shared ordering lemma or distribute
tactics across goals. These counts measure open judgments, not source
lines saved, proof-term sizes or checking speed.

wider compares the two adjacent gaps. Its second call occurs inside
the continuation of the first, with a fresh result and heap in each
pass. The first and second inequalities concern different arguments.
B leaves one proof of each. Removing the second strict inequality
while keeping the first prevents closure. This also checks that an
available proof at one call cannot fill both requirements. The final
distance checks retain failure without a selected branch and failure
of strictness on the first branch. The author still selects the guard,
derives the reversed order and supplies the two independent inequalities
for wider. The branch on the two results admits a uniform price.

The second gap condition ignores the new heap and result. No mutable
frame follows. The logical domain and hypothesis controls distinguish
noninterchangeable telescopes independently of the tactic. They do
not exercise every binder type in its matcher. Reusing a function
over fresh names must preserve dependent domains and hypotheses.
A useful next check would require a heap-dependent premise at the
second call and a real frame certificate to transport it.

The first B run independently printed axioms for gapBoth, strictGap,
distW, distD and distBoth. All five reported propext, Classical.choice
and Quot.sound. The final combined check exited 0 without warnings,
repeated those results and the baseline results above, and reported
the same three axioms for segmentGap, widerCost, widerDepth and
widerBoth. No A-to-B numerical delta can be inferred.

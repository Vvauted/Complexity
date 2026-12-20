# R47. Sharing the decisions in WorkDepth

## Decision

Use `induction len using run.induct_unfolding values key` in both proofs.
Lean already generates the control law from the existing mathematical function.
The working copy retains the original source program, `run`, `core`, `input`,
the statement of each theorem and the import of `BoundArithmetic`.
No auxiliary recursion or correspondence theorem is needed.

For fixed `values` and `key`, the generated principle has the following type
(up to binder names).

```lean
∀ (P : Nat → Nat → Prop),
  P 0 0 →
  (∀ i, values[i]? = some key → P i (run values key i) →
    P i.succ (run values key i + 1)) →
  (∀ i, ¬ values[i]? = some key → P i.succ 0) →
  ∀ len, P len (run values key len)
```

The result index matters. Plain `run.induct` provides the branch facts but
leaves the model result folded. Giving both `len` and `run values key len`
as induction targets to the unfolding principle failed with
`Too many targets`. Lean infers the result from the single target.

In `count_eval`, the motive retains the fixed buffer and heap and takes
the prefix fit as an implication. In `bounds`, it is the complete
`FunctionWorkDepth` proposition with both prices indexed by the result.
Introducing arguments **after** induction keeps the recursive certificate
available at every argument environment and heap satisfying its precondition.
A miss alone permits an out-of-range optional lookup. A valid prefix and
the current contents observation are therefore essential even on a miss.

## Checked adaptation

The following is the entire extra private lemma and the two consumers
from the scratch experiment, omitting negative checks. The surrounding
section supplies `variable (values : Array Nat) (key len : Nat)`.

```lean
private theorem read_comparison {i : Nat} {xs : Buffer .nat} {heap : Heap}
    (seen : xs.Contents heap values) (fits : i.succ ≤ values.size) :
    heap.read xs (i.succ - 1) = .ok values[i] ∧ i ≤ values.size ∧
      (values[i]? = some key ↔ values[i] = key) := by
  have hi : i < values.size := fits
  exact ⟨seen.read hi, Nat.le_of_lt hi, by simp [Array.getElem?_eq_getElem hi]⟩

/-- Total evaluation is independent of work and depth. -/
theorem count_eval (xs : Buffer .nat) (heap : Heap) (seen : xs.Contents heap values)
    (fits : len ≤ values.size) :
    count xs key len heap = Part.some (.ok (run values key len), heap) := by
  induction len using run.induct_unfolding values key
  case case1 => rw [count_eq]; rfl
  case' case2 i guard ih | case3 i guard =>
    obtain ⟨read, smaller, cmp⟩ := read_comparison values key seen fits
    simp only [cmp] at guard
    simp only [Nat.succ_sub_one] at read
    rw [count_eq]
    simp [source_eval, Nat.sub_eq, read, guard]
  simp [source_eval, ih smaller]

/-- Work includes the function wrapper. Depth only counts internal calls. -/
theorem bounds :
    FunctionWorkDepth program countId (input values key len)
      (fun _ _ => core (run values key len) + 2) (fun _ _ => run values key len) := by
  induction len using run.induct_unfolding values key <;>
    ram_source_bounds_intro (xs target n) <;>
    rintro heap ⟨hk, hn, seen, fits⟩ <;>
    simp only [Env.tail_cons, Env.head_cons] at hk hn seen fits <;>
    subst target n
  case case1 => ram_source_bounds simp [core]
  case' case2 i guard ih | case3 i guard =>
    obtain ⟨read, smaller, cmp⟩ := read_comparison values key seen fits
    simp only [cmp] at guard
  case case2 =>
    ram_source_bounds using [ih] simp [guard, core, Nat.add_mul]
    exact ⟨rfl, seen, smaller⟩
  case case3 =>
    ram_source_bounds simp [guard, core]
```

The helper derives the read, recursive fit and guard equivalence together.
Each consumer still applies it and rewrites the guard once across both
successor cases. Neither consumer decides equality again. The resource
proof still opens the environment, substitutes the two equalities, supplies
the recursive precondition and uses the existing structural arithmetic
with `core` and `Nat.add_mul`. The source proof still unfolds `count_eq`
and reduces the actual monadic action. It needs no execution, width or
budget hypothesis. The bounds remain conditional on successful realizations.

## What the framework could do

The concrete gap is read matching. A read stated at `i.succ - 1` worked
for the resource pass but source simplification reduced the index to `i`
before using the equation. Stating the read at `i` instead left the miss
with open recursive work and depth goals and unresolved comparisons.
Adding `Nat.sub_eq` to the resource simp list did not fix this.
The checked workaround keeps the original index and normalizes the
equation locally in the source proof.

First try matching a supplied successful read at a definitionally equal
index in the structural pass, checking the full read type with the same
heap and buffer. Leave unresolved indices explicit. This would let both
consumers use the ordinary `seen.read hi` form. A new recursion generator
is unnecessary here. The caller still owes contents at the reached heap,
prefix safety, the model and its relation to the implementation, and
the resource envelope. No effectful transition or disjointness theorem
is exercised by this read-only program.

## Validation

Copied the current Windows `Examples/Language/WorkDepth.lean` into
`~/complexity-loop-night/agents/r47-decisions` and retained its header,
module documentation and declarations through the section variables.
Used the shared pinned `lake env printenv LEAN_PATH`, `LEAN_NUM_THREADS=1`
and `flock "$HOME/.complexity-loop-second.lock" lean -j2 Decisions.lean`.
The initial probe checked both generated principles. The complete positive
proof passed. Scratch `#print axioms` reported no axioms for
`run.induct_unfolding` and only `propext`, `Classical.choice` and
`Quot.sound` for each of `read_comparison`, `count_eval` and `bounds`.
No public source or shared build was changed.

A second successful check included `fail_if_success` controls. The hit
and miss facts could not be used with reversed polarity. Source
simplification after clearing the induction hypothesis and the paired
pass without supplying the recursive certificate both failed to finish
the hit. A read from `heap` could not prove the same read from arbitrary
`other`, and `omega` could not extend the valid prefix by another cell.
The axiom reports were unchanged. Lean warned that `other` was unused
in the final proof term because it occurs only in the rejected attempt.

## Public BranchInduction experiment

Imported `Complexity.Tactic.BranchInduction` from the shared public path
and tried the following in the same locked scratch module.

```lean
private def routes (values : Array Nat) (key : Nat) := branch_induction (len : Nat) =>
  induction len using run.induct values key
  case case1 => branch_case zero
  case' case2 i guard ih | case3 i guard =>
    have observe := @read_comparison values key i
  case case2 => branch_case hit
  case case3 => branch_case miss
```

`Decisions.lean:59:55` reported `unresolved proof obligation in branch analysis`
on the implication from the universally quantified read lemma to
`_branchInduction.motive (Nat.succ _fvar.6044)`. Removing the observation
still failed at the same location with
`∀ (i : ℕ), ¬values[i]? = some key → _branchInduction.motive i.succ`.
Using inline `with` branches also failed. The failure precedes both clients.
The smallest reproduction in that module was independent of arrays.

```lean
private def routes := branch_induction (i : Nat) =>
  induction i with
  | zero => branch_case zero
  | succ j ih =>
    branch_case step
```

```text
Decisions.lean:109:22: error: unresolved proof obligation in branch analysis
  ∀ (j : ℕ), _branchInduction.motive j → _branchInduction.motive (j + 1)
```

A scratch `run_tac` inspected the goal after the public tactics using
`instantiateMVars`, `getMVars`, `getTag` and `isDelayedAssigned`.
The proof was `Nat.recAux ?_branchInduction.handler.zero (fun j ih => ?succ) i`.
The pending entries included both an anonymous delayed assignment and a
non-delayed tagged step of the same type. Checking every tag as a handler
rejects the former. Merely skipping it risks missing the handler inside it
during syntactic replacement. Any fix must still reject genuine holes.

The transfer question is separate. The proposed unary motive drops the
second index of `run.induct_unfolding`. The attempted clients needed to
rewrite `run` and simplify the optional comparison in each proof. Moving
the observation under the branch only supplies a polymorphic function.
It must still be applied to the actual `seen` and `fits` in each consumer.
No justification emerged for copying the traversal into a new case split.

To isolate the effect of the unary motive, I also checked both unchanged
statements directly with `run.induct values key`. The successor cases used
`rw [run]` and `simp only [guard, if_true, if_false]` before the observation.
The base cases also unfolded `run`. Both proofs passed with the same three
standard axioms. This confirms a working unary route independently of
the failed driver. Prefer the existing result-indexed principle here.

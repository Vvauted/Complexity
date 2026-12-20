# R49 input obligations after structural compilation

The two current callers need no new representation API. The structural
steps already project their inputs. The remaining repeated work is choosing
how to close conjunctions, especially when one leaf needs a frame. A separate
probe of the packed recursive predicate found one arithmetic normalization
issue. It does not occur on the actual residual goal.

## Recursive prefix

In `WorkDepth.bounds`, after `ram_source_bounds using [ih] simp [guard, core,
Nat.add_mul]`, the cost precondition is exactly

```lean
i.succ - 1 = i ∧ xs.Contents heap values ∧ i.succ - 1 ≤ values.size
```

The target key has already reduced away. The minimal evidence is
`seen : xs.Contents heap values` and `hi : i < values.size`, obtained from
`fits : i.succ ≤ values.size`. The original `⟨rfl, seen, Nat.le_of_lt hi⟩`
works. So do two uses of `constructor` with leaves `rfl`, `assumption` and
`omega`, or `simp_all only [Nat.succ_sub_one, true_and]` followed by `omega`.
Bare `assumption` fails. The branch and read evidence remain necessary to
the surrounding proof. No comparison between the two read results is
needed for this input. The original entry still simplifies `Env.tail_cons`
and `Env.head_cons` before substitution.

For comparison I explicitly instantiated the existing predicate
`input values key i (count_args xs key (i.succ - 1)) heap` in the same case.
This diagnostic alone names the generated packer. Outer `whnf` and
`constructor` expose the key equality, closed by `rfl`. Splitting conjunctions
and trying `assumption`, `rfl` and `omega` then left
`(count_args xs key (i.succ - 1)).tail.tail.head ≤ values.size`.
Reducing the left operand with `conv => lhs; whnf` before `omega` worked,
as did supplying `Nat.le_of_lt hi` directly. Neither proof needs a generated
projection lemma. The loop-specific `ram_source_locals` requires a registered
loop site. Neither call here is such a site.

## Two traversal calls

In `boundedMapPair_realizable` the first `ram_source_call` exposes
`xs.Contents heap leftContents ∧ xs.length < 2 ^ w ∧ limit < 2 ^ w`,
the last two conjuncts as a separate argument check, nesting `1 + 1 ≤ 2`
and the next statement. The first three close with

```lean
all_goals try solve | repeat' first | assumption | rfl | apply And.intro | omega
```

This replaces explicit tuple selection using `observedLeft`,
`leftLengthFits` and `limitFits`. It leaves the second call intact.
After that call the compound feasibility goal is

```lean
ys.Contents finalHeap rightContents ∧ ys.length < 2 ^ w ∧ limit < 2 ^ w
```

Here `finalHeap` denotes the first call's actual returned heap. The last two
proofs are `rightLengthFits` and `limitFits`. The first requires all of

- `observedRight : ys.Contents heap rightContents`
- `separated : xs.Disjoint ys`
- `xs.PreservesOutside heap finalHeap` from the first postcondition, paired
  with the mapped left contents

The separate totality input needs that same first conjunct. The private
`boundedMapPairCost` still specializes both callee costs by the two size
equalities and supplies the total frame at each call. Its second cost and
totality inputs both ask for the right contents at the intermediate heap.
The simple conjunction pass fails on these heap obligations.
Existing `buffer_frame` closes them, including compound feasibility.
No extra private adapter, unfolding of the traversal or new certificate was
needed. Positivity and both element increment ranges are still supplied to
the realization contracts. The cost proof does not establish them.

## Failure checks and recommendation

Scratch `fail_if_success` checks rejected the recursive goal after clearing
`seen` or clearing both bound proofs and their dependent guard and read.
The packed test rejected argument `i + 1` for expected length `i` and an
arbitrary other heap even with a successful instance on the original heap.
The first traversal's continuation resisted both the simple pass and
`buffer_frame`. At the second call, plain assumption failed with only the
entry observation for the right view. Removing separation or removing
that observation separately prevented framing in both proofs. These are
checks of tactic behavior on the supplied evidence.

For an optional post-pass, try direct evidence first, split only determined
conjunctions and use definitional reduction on projected numeric operands
before arithmetic. Reuse the existing frame solver where available. Commit
only a complete proof of the focused input and restore the original goal
on failure. Keep the actual heap, view and index fixed. These cases give
no reason to search unrelated hypotheses for replacement arguments or to
add a read equality rule specifically for these inputs.

## Validation

Copied the current callers and traversal sources to private WSL scratch
`~/complexity-loop-night/agents/r49-inputs`. Inspected residual goals with
`trace_state` in a combined probe. Corrected scratch encoding and a nested
tactic indentation error. The packed arithmetic failure above was reproduced
with the original imports. Final checks ran separately with each caller's
original imports, the pinned public lake environment, `LEAN_NUM_THREADS=1`
and exclusive `flock "$HOME/.complexity-loop-second.lock"` for each
`lean -j2 Inputs.lean` and `lean -j2 Pair.lean`. Both exited successfully.
`#print axioms` reported only `propext`, `Classical.choice` and `Quot.sound`
for each of `WorkDepth.bounds`, `boundedMapPair_realizable` and
`boundedMapPair_costBound`. The pair probe ends at that cost theorem.
Launch, execution and runner theorems were outside this check. No shared
build or public Lean edits.

# R47 resource consumer

## Scope and design

Use the shared comparison and descent proof with the entire existing
`FunctionWorkDepth` goal as motive. Its hypothesis for a grandchild must
work for the actual recursive arguments and heap. Only `splayCostPre` is
required, with its argument equalities and `BufferTree.Rep`. There is no
uniqueness or separation premise. A successful realization is still
required by the conditional bounds. These bounds supply no termination
argument and the source proof need not know any budget.

## What the author supplies

The named induction selects the child and grandchild and supplies strict
comparisons or equalities. No node count, strong induction wrapper,
smaller-size proofs or hand-built split on comparisons remains here.
The shared law itself still implements that selection by tree induction.
It does not establish a search-depth inequality or any RAM budget.

The consumer opens the common input once per nonempty goal with the same
tactic block, substitutes the two argument equalities and obtains heap
reads from the representation. Child reads must still come from the
selected side. No read is transported across a rotation. The rotation
pairs, layer allowance and recursive arithmetic lemma remain private.

The local `initialAllowance` packages monotonicity of multiplication.
Five nonrecursive node cases instantiate it on the actual tree. The four
recursive cases still identify their search-depth decrease, split on
the selected grandchild for `searchDepth`, invoke `recursiveRoom` and
select rotation contracts. This mathematical split handles empty trees
and does not select the recursive call. The final common `simp_all only`
reconciles the evaluated call arguments and heap reads with the recursive
precondition. It still simplifies the whole local context. There is no
private tactic or new library rule.

## Failed checks and remaining automation

* Omitting the initial allowance left `case budget` goals. The first
  attempt also failed on a recursive call in `rightHit` and reached
  `timeout at whnf` at the existing 800000 heartbeat limit. Reinstating
  the allowance and grouping child reads by side isolated the guard issue.
* In `rightEnd` the context had `r : key z < query` and a zero right
  read, yet the proof attempted a left recursive call. Supplying
  `Nat.not_lt_of_gt r` makes the earlier test explicitly false.
* With only the root and left-test exclusions, `rightLeft` still left
  `⊢ value✝ = BufferTree.root x ∧ True` with
  `BufferTree.root y = value✝`. The right subtree tests the greater
  direction first. The false guard follows from `query < key child`.
  Automating these implications at the branch consumer would remove
  repeated work without adding hypotheses to the induction law.

## Validation

In the isolated WSL resource directory I first checked the binder order
of `splayInduction` with a scratch copy of Descent. The complete consumer
checks used the shared pinned `LEAN_PATH` alone, without the scratch
directory on the import path. Each Lean invocation acquired the exclusive
shared build lock separately, with `LEAN_NUM_THREADS=1` and `lean -j2`.
The final `lean -j2 Examples/Language/SplayWorkDepth.lean` exited 0,
including both projections and both compatibility names. The scratch-only
`#print axioms Complexity.Language.Examples.Splay.splay_workDepth_at`
reported `[propext, Classical.choice, Quot.sound]`. Output from failed
elaborations was discarded as proof evidence. The existing heartbeat and
recursion limits, coefficients and theorem statements are unchanged.
No shared build or separate source termination check was run here.

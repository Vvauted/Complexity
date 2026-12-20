# R60 selecting observations in splay

## Design

Use the left-left case of the existing paired descent to cover a known
root and child, plus the unknown subtree selected by recursion. Keep the
real entry heap, search comparisons, recursive contract, rotation charge,
layer allowance, progress and depth. Test the generated argument entry
separately from projecting proof fields. Keep the original representation
by simplifying a copy with only the author's two rules. Compare a direct
conjunction pattern with the existing selected-observation tactic.

The coordinator owns any general tactic and shared builds. All Lean probes
are in isolated WSL scratch under the shared lock with the pinned public
path. The published theorem and settings remain unchanged.

## Entry issue

In the isolated left-left branch, `rintro heap ⟨rfl, rfl, represented⟩`
substituted away the mathematical `root` and `query`. The context retained
`currentRoot`, `currentQuery` and projections of the generated environment.
The search progress proof could no longer refer to its original variables.
This happens before selection, so a tactic acting only on the representation
cannot repair the lost names. The following ordinary entry worked.

```lean
ram_source_bounds_intro (keys left right currentRoot currentQuery)
rintro heap ⟨hr, hq, represented⟩
simp only [Env.head_cons, Env.tail_cons] at hr hq represented
subst currentRoot currentQuery
```

The useful entry improvement would normalize the precondition's argument
projections before substitution. It should keep the predicate and actual
heap and avoid forcing this change on unrelated callers.

## Ordinary Lean and selected facts

Simplifying a copy with `BufferTree.Rep.node_iff` recursively exposed the
two known nodes and left the representation of the unknown subtree.
The left-left case still needed the conjunction pattern
`⟨_, _, _, _, ⟨_, _, _, _, _, _⟩, _⟩`. The other orientation would put
the inner pattern in the final field. `with_observations [facts]` alone
did not expose the child read. The two-level pattern did expose it, and
neither that read nor the subtree assertion transferred to another heap.

Adding `BufferTree.root` to the simplification turned the unknown
`BufferTree.root x` into a match on `x`. Both named and anonymous
patterns then left `value = BufferTree.root x` at the recursive input.
Selecting the child read again with `with_observations` did not help.
Restating the exact read by assumption worked but would reintroduce
manual bookkeeping. Omitting root simplification entirely failed
branch selection. Simplifying only the known parent link worked.
Using the two constructor equations `BufferTree.root.eq_1` and
`BufferTree.root.eq_2` instead kept unknown roots intact and the
anonymous pattern passed. Only the node equation fired in this branch.
The successful branch proofs had only `propext`, `Classical.choice`
and `Quot.sound` in their axiom reports. Failed probes were excluded.

## Public ObservationRules

The direct import exposes the selected input without replacing its
proof. The isolated recursive branch passed with the following setup.

```lean
ram_source_bounds_intro (keys left right currentRoot currentQuery)
intro heap input
expose_observations [input] simp [splayCostPre, Implementation.splay_onArgs,
  Env.head_cons, Env.tail_cons, BufferTree.Rep.node_iff,
  BufferTree.root.eq_1, BufferTree.root.eq_2]
subst currentRoot currentQuery
```

The extra `dsimp` then had nothing to do. Using the entire root definition
in this list still left the recursive value equality open. The equations
are the existing Lean constructor rules. No new projection or read lemma
is needed. The pass recovers the branch observations, recursive subtree
and original input without counting or naming proof fields.

The first integrated attempt exposed a separate issue. When names were
assigned with `case'` after projection, Lean named the newest anonymous
proofs. For example, `x` became the child's right-link read. Assigning
the induction names and proving the four mathematical progress facts
before projecting the selected input avoids depending on the order or
number of new hypotheses.

## Final verification

The migrated `Examples/Language/SplayWorkDepth.lean` passed with the
public r60-multi build, using locked `lean -j2` in the slot 1 scratch.
The same run included scratch controls and axiom queries. Selection
without the node equivalence failed to supply the child read and subtree
pair. With it, both were available on the actual heap, while neither
could be selected at an unrelated heap. For an unknown tree, projecting
a conjunction preserved the representation but did not imply a root
read. A separate check reused the original representation after selection.

`#print axioms` on `layerRoom`, `splay_workDepth_at`, both
`_of_workDepth` projections, `splay_costBound_at` and
`splay_depthBound_at` reported only `propext`, `Classical.choice` and
`Quot.sound`. The final run had no warnings or residual goals.
The author retains the choice of characterization rules, argument
substitutions, search progress, layer allowance and applicable contracts.
No private adapter, per-branch unpacking or renamed observation fields
remain. The algorithm, claims, assumptions, costs, depth and settings are
unchanged.

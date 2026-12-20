# R47 investigation of shared splay induction

## Scope and plan

The 25/25/20/15/10/5 priorities put this investigation in proof reuse and
callee contracts. The coordinator owns the tactic and shared builds.
The initial assignment covered scratch checks and this log. After the
scoped driver became public the assignment expanded to the shared
descent law and source consumer. No executable or second search function
was added.

The test is whether the same proof of case coverage and descent can feed
the source result and the more widely quantified resource rule. The
semantic client must need no price. The work and depth client must keep
the original precondition even for inputs without uniqueness or separation.

## Existing induction and the smallest useful interface

In pinned Lean, `#check searchDepth.induct` and `#check searchFocus.induct`
both gave six cases. Their recursive premises concern a **nonempty child**.
Specializing either premise to the desired predicate does not yield the
grandchild predicate. An empty grandchild still receives an actual recursive
call. The charged descent may then be only one search edge. The proof that
the selected depth plus one fits the outer depth splits on that grandchild.

`#check Tree.brecOn` and `#print Tree.below` showed that structural
course-of-values induction already provides the required evidence.
`Rep.rec` fixes the buffers and heap and directly supplies child premises.
Using that specialized induction as the outer rule would lose the general
callee contract. With key and query fixed, use `P : Tree Nat → Prop`.
The six nonrecursive cases are empty, root hit, either missing child and
either child hit. Four recursive cases give both strict comparisons and
only the selected grandchild hypothesis. For example the left-right case is

```lean
∀ z y x c b, q < k z → k y < q → P c → P (.node z (.node y x c) b)
```

The ordinary Lean proof used trichotomy at root and selected child.
The four projections from `below` are `.1.2.1.1`, `.1.2.2.1`,
`.2.2.1.1` and `.2.2.2.1` for LL, LR, RL and RR. These work for
empty subtrees. The handwritten theorem still spells out the handlers
and wires their arguments. It proves no facts about writes or prices.

## Two independent instantiations

* Fix the three buffers and their pairwise disjointness outside induction.
  Take `P t` to be `∀ {h}, Rep k keys l r h t → t.inorder.Nodup →
  AccessResult k keys l r q t h`. The scratch proof closed all branches
  against existing public source lemmas. Each recursive application still
  selected both subtree representations and both inorder uniqueness lemmas.
  No size arithmetic or budget was needed.
* Take `P t` to be the full `FunctionWorkDepth` for
  `Implementation.program`, `Implementation.splayId`, `splayCostPre k q t`,
  work `splayLayerBound * (searchDepth k q t + 1) + 2` and depth
  `splayDepthBound t`. This specialization checked with its handlers
  explicit. The IH can be used at fresh arguments and heap. The caller
  must supply their actual precondition. A separate LL check derived it
  for `Implementation.splay_args keys l r (root x) q` at the original
  pre-call heap, using `simp only [Rep.node_iff]` and the generated
  argument equations. The LL progress inequality also checked for both
  shapes of `x`. This does not discharge the resource handlers.

## Validation of ordinary Lean induction

WSL inherited the Complexity checkout. Only the isolated
`~/complexity-loop-night/agents/r47-indexed/Indexed.lean` was checked,
using the shared pinned Lake environment, `LEAN_NUM_THREADS=1` and
`flock "$HOME/.complexity-loop-build.lock" lean -j2 Indexed.lean`.
The first empty handler supplied an extra lambda after Lean introduced
the implicit heap. That run failed and its recovery output was discarded.
Removing the extra binder gave exit 0. The scratch `#print axioms` output
for `search_induction`, `access`, `work_induction` and `progress` listed
only `propext`, `Classical.choice`, `Quot.sound`. For `left_left_pre` it
listed only `propext`, `Quot.sound`.

## Published driver and diagnosis

The first public `Complexity.Tactic.BranchInduction` check failed at
`Indexed.lean:18:40` on the outer `branch_induction`. After
`induction t using Tree.brecOn` and splitting the two levels, the RR leaf
was `have ih := below.2.2.2.1`, `clear below`, `branch_case rr`.
Lean reported an unresolved branch analysis obligation with an unbound
grandchild in the displayed goal. Plain `Nat` induction failed at 10:14.
Neither selecting a hypothesis nor using named alternatives was necessary.
The smallest failure at 20:11 was

```lean
def one := branch_induction (i : Nat) =>
  branch_case allInputs
```

```text
error: unresolved proof obligation in branch analysis
  ∀ (i : Nat), _branchInduction.motive i
```

An isolated `run_meta` check reconstructed the intro and revert on
`∀ i : Nat, True`. Shell substitution of Lean name quotations initially
corrupted the diagnostic file. Using explicit Lean name constructors fixed
the invocation. After setting the handler tag, `getMVars` of the
instantiated root returned an anonymous delayed assignment and the
distinct, correctly tagged pending handler. In this minimal test,
assigning the handler to a fresh local, reinstantiating the root and
abstracting the local produced `fun handler i => handler i` with no
metavariables. Lean's meta-level `check` accepted it. This is a diagnostic
for the coordinator, not a change to the driver. Any remaining untagged,
unresolved obligations must still fail.

## Observation reuse and controls

The follow-up check replaced all four source-side nested projections
with `simp only [Rep.node_iff] at h` then `grind only` on the selected
subtree goal. This works because the tree shape is exposed but the
grandchildren remain variables. The two uniqueness projections per
branch remain explicit. No private replacement for a source lemma was
used. The existing `AccessResult` lemmas internally unpack the same
root and child again for evaluation. Merely passing those lemmas a
second bundle of reads would leave their work intact.

For a resource branch the structural pass needs the individual nonzero
and read equalities in context. Derive them once from the instantiated
current-heap representation at branch entry. Keep the original proof
available for source consumers. If a common observation eliminator is
added, it should operate on this local proof after introducing arguments,
without fixing the heap in the induction rule. Reads after recursion or
a store still need actual frame or update evidence.

Lean exited 0 with `fail_if_success` controls on the omitted recursive
result, interchanged root and child guards, and availability of
`l.Disjoint r` by assumption before introducing it. These are local
application checks, not a proof of logical independence. The final
application with separation and both correct guards succeeded.
`#print axioms source_controls` and the revised `access` reported only
`propext`, `Classical.choice`, `Quot.sound`.

The independent LR resource check kept the original representation and
exposed both levels of fields with the following ordinary tactics.

```lean
have fields := h
revert fields
simp only [Rep.node_iff, and_imp]
intros
```

This supplied the two nonzero proofs, both key reads, the left link
to the child and its right link to the selected grandchild by assumption.
The actual generated callee precondition followed by simplifying
`splayCostPre`, `Implementation.splay_onArgs`, `Implementation.splay_args`,
`Env.head_cons`, `Env.tail_cons`, `true_and` and using the grandchild
representation. An earlier version also unfolded `root` globally and
left a match on an unknown subtree equated to its folded root, so the
last assumption failed. Keeping `root` folded fixed it. The combined
ordinary induction and observation checks exited 0. Lean reported only
`propext` and `Quot.sound` for `#print axioms left_right_reads`.

## Decision and outstanding work

The standard recursor establishes descent. A working driver can remove
the manually duplicated handler signatures and their argument wiring
when the same control proof is consumed twice. It still needs the two
comparisons, selected projection and removal of `below` from the exported
context. Exporting all of `below` would expose unrelated recursive
evidence. Keep the proof at the level of guard selection. It need not
copy any read, store, rotation or post-call control flow. Ordinary
simplification sufficed for exposing reads in the checks above.

## Scoped driver and source integration

The scoped public revision passed plain Nat induction, then generated
the tree principle and specialized it to the exact paired motive in
scratch. The Nat principle needed no axioms. The scratch tree version
used general `lt_trichotomy` and the tree and paired specialization
reported `propext`, `Classical.choice` and `Quot.sound`. The public
law uses `Nat.lt_trichotomy` directly.

The law in `Examples/Language/Splay/Descent.lean` takes only key and
query before its motive. Here are the exported case binders in order.

```lean
induction tree using splayInduction key query with
| empty
| leftEnd z b g
| leftLeft z b g y x c f ih
| leftHit z b g y x c e
| leftRight z b g y x c f ih
| hit z a b e
| rightEnd z a g
| rightLeft z a g y c x f ih
| rightHit z a g y c x e
| rightRight z a g y c x f ih
```

Here `g` and `f` are the strict comparisons in the named directions.
Equality is oriented `query = key node`. The selected hypothesis is
on `x` for matching directions and `c` for opposite directions.
The driver eliminated handwritten case signatures and their wiring.
The author still chooses projections and clears `below` at every leaf.
Both clients can now share this proof of coverage and descent.

In `Correctness.lean` the first recursive application failed at scratch
line 73 with unknown `represented` and `unique`. Both named case syntax
and explicit alternatives left the generalized heap, representation and
uniqueness under binders in recursive cases. Reducing the projected IH
alone did not resolve it. After closing terminal cases a single
`all_goals intro heap represented unique` sufficed. The four recursive
applications use the existing source lemmas and explicit uniqueness
projections, then share a single simplification and conjunction proof.
No private adapter, resource premise, size arithmetic or duplicate
guard analysis was added. The source lemmas still handle the real reads
and post-call writes internally.

The isolated WSL check copied only the assigned Lean files. Under the
same exclusive lock, Lean compiled Descent with `-j2 -o` into the scratch
module tree. The first consumer invocation failed at import line 6
because the scratch Examples root shadowed the pinned public objects.
Local symlinks to pinned Splay dependencies, excluding the assigned
modules, resolved it. Lean checked the complete assigned Correctness
module with scratch-only axiom queries and exited 0. The final
`#print axioms splayInduction` reported no axioms. For `splay_eval` and
`splay_correct` Lean reported only `propext`, `Classical.choice`,
`Quot.sound`. No shared WSL source or build output was modified.

The paired specialization alone proves no work or depth bound. The
resource client separately owes the compiled branch passes, helper
contracts, progress inequalities, arithmetic and post-call behavior.

## Check against the published Descent module

Copied the Windows Correctness module alone to scratch as `Consumer.lean`
and used `LEAN_PATH="$(lake env printenv LEAN_PATH)"` from the shared
checkout with no scratch prefix. The locked `lean -j2 Consumer.lean`
exited 0. The imported law printed the plain `motive` binder and the same
handler order. Scratch `#print axioms` reported no axioms for
`splayInduction` and only `propext`, `Classical.choice`, `Quot.sound` for
`splay_eval`, `splay_correct` and `splay_total`.

A second locked scratch check on the same path passed with the named
`motive` set directly to the complete `FunctionWorkDepth` predicate.
`#print splayCostPre` confirmed that the argument root and query equations
and the current-heap representation already belong to the contract.
Introduce them inside each handler after induction. Quantifying them
again in front of the paired predicate would duplicate premises.
The specialization required neither uniqueness nor disjointness.
This check inspected the resource interface only.

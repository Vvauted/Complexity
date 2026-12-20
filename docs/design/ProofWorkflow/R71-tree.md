# R71 left-right splay descent

## Isolated consumers

Use the complete `AccessResult.zig_zag_left` path from
`Examples/Language/Splay/CorrectnessLeft.lean` and the matching
`leftRight` step of `Examples/Language/SplayWorkDepth.lean`.
The input tree is `node z (node y a inner) d`. The shared guards are
`query < key z` and `key y < query`. The selected recursive input
is `inner` even when empty.

The source client retains the original representation, inorder
uniqueness, disjoint views and recursive `AccessResult` at the input
heap. The resource client takes exactly the corresponding recursive
`FunctionWorkDepth` hypothesis supplied in that case by
`splayInduction`. Its entry remains `splayCostPre`, with the argument
equalities and representation. It takes no uniqueness, separation or
functional correctness premise.

## Mathematical boundary

The shared equations refer only to the input tree and key comparisons.
A nil grandchild contributes one search edge and stops at the child.
A nonempty grandchild contributes two edges before continuing its search.
The source proof must connect that distinction to the returned shape
through `recTrace.eq_nil_iff`. The resource proof needs only at least
one edge of progress. It never needs to know what the recursion returned.

The following single lemma supplied both equations in scratch. The
negative check removes just the child comparison and requires a full
solution. The remaining outer guard cannot determine the turn at `y`.

```lean
private theorem leftRightSearch (key : Nat → Nat) (query z y : Nat) (a inner d : Tree Nat)
    (outer : query < key z) (turn : key y < query) :
    searchFocus key query (.node z (.node y a inner) d) =
      (if inner = .nil then .node y a .nil else searchFocus key query inner) ∧
    searchDepth key query (.node z (.node y a inner) d) =
      searchDepth key query inner + (if inner = .nil then 1 else 2) := by
  fail_if_success solve | clear turn; cases inner <;> simp [searchFocus, searchDepth, outer]
  cases inner <;> simp [searchFocus, searchDepth, outer, turn, Nat.not_lt_of_gt turn]
```

## What each proof consumes

The source client obtains both conjuncts before splitting on `next`.
The recursive evaluation, representation, trace and frame are the
original four observations. The real right-link update uses
`descent.replace_right` on the recursive heap in both cases.

* If the result is empty, substitute the original empty grandchild
  using the trace. Rebuild the parent, rotate right and compose the
  frame. Rewrite the two equations with `if_pos rfl` and
  `searchDepth_nil` to construct `zigLeft`.
* If it is a node, the trace rules out an empty input. Use the actual
  child rotation, replacement of the root's left link and final root
  rotation. Rewrite both conditionals with `if_neg innerNonempty` and
  use `zigZagLeft recTrace`.

Both branches retain `source_replay Implementation.splay_eq` with the
actual call and store results. The focus and depth are indices of the
same `SplayTrace` as before. The arithmetic lemma does not supply a heap
observation or a source execution.

The independent resource client discharges the selected progress
obligation by rewriting with the depth projection alone.

```lean
  have progress : searchDepth key query y + 1 ≤
      searchDepth key query (.node root (.node child x y) other) := by
    rw [(leftRightSearch key query root child x y other outer inner).2]
    split <;> omega
```

The rest of the isolated case uses the original `layerRoom`, rotation
prices and nesting equations, input projections and
`ram_source_bounds +local` with both rotation budgets. Work remains
`splayLayerBound * (searchDepth key query tree + 1) + 2` and depth
remains `splayDepthBound tree`. No price was used to prove source
termination. This is a proof of the induction step, not a replacement
whole-tree theorem.

## Validation

The isolated `LeftRight.lean` used the shared pinned imports and the
first exclusive WSL build lock with `LEAN_NUM_THREADS=1` and `lean -j2`.
Only the selected source branch and matching resource case were compiled.
The proof retained the existing recursion and heartbeat limits. Lean
exited 0 without warnings, including the missing-guard refusal.
Scratch `#print axioms` reported `[propext]` for `leftRightSearch` and
`[propext, Classical.choice, Quot.sound]` for each of
`AccessResult.zig_zag_left` and `leftRightBounds`.

## Interface comparison and recommendation

A separate locked `#check` probe of all three induction rules passed.
`searchFocus.induct_unfolding` has motive `Tree ℕ → Tree ℕ → Prop`.
`searchDepth.induct_unfolding` has motive `Tree ℕ → ℕ → Prop`.
Each recurses one edge into a nonempty child and stops at an absent
child. Combining them would still require a second comparison and
an explicit account of the recursive call on an empty grandchild.
`splayInduction` already gives precisely the two comparisons and
the grandchild hypothesis with an independent motive for each client.

Keep that induction and use an ordinary conjunction for the two
mathematical equations. The existing one-edge focus and depth lemmas
can prove each component separately. Here one split on the grandchild
and ordinary simplification prove both together. Rewriting the depth
component and splitting the numeric conditional is about as direct
as the existing progress proof. The main gain is that the source and
pricing proofs cannot silently use different accounts of an empty edge.

The reusable engineering work is selecting the already justified
recursive hypothesis, replaying actual effects and matching the
recursive input to the priced call. The existing induction, replay
and local bound rules handled those tasks in this case. Keep the
search convention, emptiness argument, exact rotation trace and frame
composition visible. This experiment gives no reason to add a new
branch language or a tactic that derives prices from correctness.

## Public integration and resource handoff

For the existing case binders in `SplayWorkDepth.lean`, the proposed
replacements for the four progress proofs are the following. Arguments
after the two node labels are the three subtrees in left-to-right order.
The last two arguments are the outer and inner comparisons.

```lean
  case' leftLeft root other outer child x y inner recursive =>
    have progress := (search_left_left key query root child x y other outer inner).progress
  case' leftRight root other outer child x y inner recursive =>
    have progress := (search_left_right key query root child x y other outer inner).progress
  case' rightLeft root other outer child x y inner recursive =>
    have progress := (search_right_left key query root child other x y outer inner).progress
  case' rightRight root other outer child x y inner recursive =>
    have progress := (search_right_right key query root child other x y outer inner).progress
```

The conclusion is `searchDepth key query grandchild + 1 ≤ searchDepth key query tree`.
The original recursive hypothesis remains available to the local bounds
pass. No change to the motive, guards or pricing rules is required.

### Integration results

The public version gives names to the two equations with
`SearchDescent.focus` and `SearchDescent.depth`. Its `progress` theorem
rewrites with the latter and checks both possible increments. The
four turn theorems split only on the selected original grandchild.
In particular the child itself is the focus when that grandchild is
empty. Each proof reduces the two mathematical functions under the
supplied comparisons. There are no private turn adapters.

Each existing recursive source proof obtains its turn fact once
before inspecting the returned tree. The original recursive trace
still proves whether the input grandchild was empty, so both branches
can rewrite with the same two projections. The single and double
rotation constructors, heap operations, framing and source replay
are unchanged. All four original source signatures and all one-edge
search laws remain intact. This shares the search arithmetic with
the independent progress client without identifying a search edge
with a fixed execution charge.

Two checks ran separately under the exclusive slot 1 WSL lock with
the pinned public dependencies, one Lean invocation per lock acquisition.

* The complete updated `Search.lean` passed without diagnostics.
  Scratch `#print axioms` returned `[propext]` for each of the four
  search theorems and `[propext, Quot.sound]` for the progress theorem.
* An isolated combined module included the new search declarations
  with the complete left and right proof bodies. Each of the four
  progress expressions above was checked against its actual selected
  grandchild and parent depth. Removing the inner comparison prevented
  direct simplification from proving each corresponding inequality.
  The complete check exited 0 without warnings. Scratch `#print axioms`
  for `AccessResult.zig_zig_left`, `AccessResult.zig_zag_left`,
  `AccessResult.zig_zig_right` and `AccessResult.zig_zag_right`
  each returned `[propext, Classical.choice, Quot.sound]`.

The combined check does not replace the coordinator's cross-module
build. No resource file, induction principle, compiler setting or
shared artifact was changed in this migration.

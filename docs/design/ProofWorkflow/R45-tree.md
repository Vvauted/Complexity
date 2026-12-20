# R45 tree changes

## Design and ownership

This slice covers physical frames, conserved facts and call composition, the
first three priorities in the 25/25/20/15/10/5 plan. The coordinator owns
the shared builds and exports. The tree module specializes the public
`Heap.Change` to `Rep`, `Tree.inorder` and `linksFor left right`. Factoring
`linkCells` through that list function in the defining module avoids a second
physical address formula. The three existing disjointness proofs stay separate
so callers can pass them in the order already required by `Rep`.

For a change `c` to one child, `c.replace_left p u kl kr lr` or
`c.replace_right p u kl kr lr` returns a heap, the successful store from
the child's final heap and a parent change. Here `p` represents the initial
node, `u` gives unique inorder identifiers and the separation proofs cover
keys/left, keys/right and left/right. The corresponding `c.rebuild_left`
and `c.rebuild_right` take one more proof, new root equal to old root,
and keep the child's final heap. Use `c.nodup u` for uniqueness at the
new model and generic `c.trans next` for consecutive changes.

## Initial measurement

At 7146672 the left-left path in `Examples/Language/Splay/CorrectnessLeft.lean`
reconnects a returned subtree with a write at the child and no write at the
outer parent. The original passage from obtaining the update through widening
the frame spans 14 lines, with child representation and uniqueness already
available. The following rotation requires a separate frame rewrite.

Before publication, WSL scratch `~/complexity-loop-night/agents/r45-tree`
retained `Baseline.lean` and `Baseline.log`. The standalone `reconnect` proof
takes the initial nested representation, uniqueness, three disjointness
proofs and the returned representation, inorder equality and frame. It
produces a successful inner link write, final outer representation,
uniqueness and original outer frame. Its eight body lines include child
extraction, two existing Update operations, an explicit nested inorder
equality, dependent transport and a footprint inclusion. No private helper
is involved. Locked Lean passed and `#print axioms reconnect` reported
only `propext`, `Classical.choice` and `Quot.sound`.

## Adaptation and limits

With the identical standalone statement the proof takes five body lines.
The comparison is eight to five for the isolated proof, separate from the
14-line original passage. The new body still extracts the child, packs
`⟨r, e, f⟩` once, passes the original separation and uniqueness evidence
to both levels and projects the result. It needs no explicit nested list
rewrite, dependent transport or footprint inclusion. The right-right
proof uses the same five steps. Neither test uses a private adapter.

The reusable cost is one abbreviation, two replacement proofs (five
body lines each), two rebuild proofs (four each) and one line for
`nodup`. There are no private declarations or new instances. The four
rules call existing Update proofs. Each uses list congruence, and each
no-store rule widens the child frame using the corresponding subtree
inclusion. The list footprint comes directly from the coordinator's
`linksFor` definition. No new physical set or conversion lemma is needed.

The author still identifies the changed child, proves initial representation,
uniqueness and pairwise view separation, and supplies the returned change.
Keeping a link requires root equality. An actual replacement exposes a
store equation that the source proof must connect to its execution.
The change alone implies no evaluation, termination or resource bound.
This measurement excludes rotation and program proofs.

## Failures and final validation

All checks used WSL in the isolated directory above with the public
`lake env printenv LEAN_PATH`, `LEAN_NUM_THREADS=1` and one
`flock "$HOME/.complexity-loop-second.lock" lean -j2` invocation at a time.
The initial public cache lacked the dependencies. Checks waited for
publication without copying or rebuilding shared dependencies.

* `Adapted.lean` and its log retain the first failure. Both parent paths
  elaborated, but `(c.trans n).nodup u` tried to resolve a field on
  `Heap.Change`. Several premises used only in rejected terms also produced
  unused-variable warnings. The final checks use the separation premises
  in a positive partial application and mark the negative-only inequality.
* `Change.lean` copied unchanged from the assigned Windows module passed
  directly. `Checked.lean` importing the published module also passed,
  with no warnings. Both `Change.nodup (c.trans n) u` and a typed
  `have total : Change key keys left right h a t next := c.trans n`
  followed by `total.nodup u` work. This preserves generic composition
  without a tree-specific alias.
* The retained `fail_if_success` controls reject unpacking a replacement
  without left/right separation and supplying root inequality to rebuild.
  Two concrete trees have inorder `[1, 2]` and distinct roots 1 and 2.
  Rebuilding the right child with `rfl` fails there. Replacement proves
  the store of 2 with the original frame under the stated premises.
* `Checked.log` records `#print axioms` for all five operations and both
  two-level proofs. `nodup` uses `propext` and `Quot.sound`. The remaining
  six report those two and `Classical.choice`, matching the baseline.
  No shared build, consumer edit or umbrella edit was performed here.

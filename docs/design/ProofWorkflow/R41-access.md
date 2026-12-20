# R41 access costs

The archived `Sequence` module supplies actual invocation counts, their
depth bound, preserved inorder and a rotation certificate at every valid
index. All four lemmas query that history directly. No new run, record,
price premise or dependency on another Complete module is needed.

* `steps_le_linear` transports `searchDepth_le_numNodes` along inorder
  preservation. It requires no ordering.
* `steps_le_of_repeat_hit` transports order and membership to the earlier
  tree. Search correctness and the trace's root equation put the matching
  key at the next root. The recorded depth bound then pays one factor.
  Clients supply adjacent valid calls, equal queries, strict initial key
  order and membership. The result does not cover arbitrary repeated misses.
* `steps_add_potential_le_of_focus` scales `SplayTrace.access` by the
  instruction factor and combines it with the recorded bound.
  `sum_steps_add_potential_le_of_focus` telescopes over any prefix, keeping
  the subtraction of the selected subtree's rank and both endpoint potentials.

The first compile rejected a case split with a hypothesis location and
a rewrite under an unapplied potential expression. Generalizing the next
tree in both hypotheses and simplifying the potential application fixed
these issues. Locked WSL Lean compilation passed. A separate scratch check
verified the empty prefix and rejected application without membership
before accepting it with membership. All four axiom scans reported only
`propext`, `Classical.choice` and `Quot.sound`. No local obligations remain.

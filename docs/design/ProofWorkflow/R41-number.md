# R41 numbering

The archived access proofs start from represented node identifiers.
`Tree.length_inorder` already relates the traversal to the node count.
This assignment supplies the missing host-side conversion for any key tree.

* `inorderIds t start` places the root after the left interval.
  `inorderIds_inorder` identifies the full traversal with `List.range'`.
  Its length, membership and uniqueness supply the size and safety facts.
* `number t` starts at one and reads the original inorder list at `id - 1`,
  defaulting to zero outside the list. The private `decode` induction splits
  the mapped list at each left subtree's length to recover both children.
  No key ordering or uniqueness premise enters this proof.
* The initial sandbox denied WSL access. Approved WSL execution succeeded.
  A scratch probe found no `List.range'_add` in the pin. Rewriting
  `List.range'_append` backwards supplied the split. The module compiled
  on the first locked `lean -j2` run.
* A separate locked import checked empty input, arbitrary child positions,
  and exact identifiers and decoding on an unordered five-node tree with
  repeated zero and nine keys. Axiom checks reported `propext` for
  `inorderIds_inorder` and `propext`, `Classical.choice`, `Quot.sound` for
  `number`. Both witnesses are explicit.
* No numbering obligations remain. Storage, width, execution and search
  semantics belong to the other R41 modules. The compiler encoding import
  provides the requested namespace only. No machine hypothesis is used.

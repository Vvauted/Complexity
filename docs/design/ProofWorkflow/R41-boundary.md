# R41 predecessor and successor on a miss

## Design and prior evidence

The archived search selects the last visited node. The existing
`Answers` result decodes its identifier and reads its key from the halted
state. Neither missing-child direction by itself establishes extremality
among all original keys. Keep that mathematical step independent of RAM
and import only `Complete.Semantics` for the history corollary.

## Proof

`searchFocus_no_gap key query tree ordered nonempty` proves membership
and exclusion of every key in the open interval between the query and
the focus key. On descent the induction hypothesis covers the chosen
subtree. Its membership conclusion places the focus strictly on the
chosen side of the parent, so the parent and the entire skipped branch
lie outside the interval. The empty-child cases stop at the parent.

`miss_boundary history ordered nonempty i hi miss` uses `Answers.empty`,
`last`, `ordered` and `inorder` to apply that lemma at the actual call.
`returned` identifies the nonzero index and `keyAt` identifies its word
in halted memory. Excluding equality gives the greatest smaller or least
larger key by explicit universal inequalities over the initial keys.
The caller supplies strict order, nonemptiness, a valid index and absence.
No additional representation, separation, width or cost premise is needed.

## Checks

The first locked WSL compilation of `Boundary.lean` passed without Lean
warnings against the pinned public imports. A separate locked stdin
check of both theorems reported only `propext`, `Classical.choice` and
`Quot.sound`. No failed proof attempts or pending local obligations.
Aggregate imports and the full build remain with the coordinator.

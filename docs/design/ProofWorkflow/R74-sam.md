# R74 indexed table reads in the suffix automaton

## First probe

At the public r74-indexed build, the isolated joint Round and Loop
check used `source_path +reads using [seen.read]` on each branch,
retaining the two explicit edge observations from `found` and the
nonzero done hint `stop.resolve_left zero`. Root and zero done passed.
Install, direct, split, redirect, nonzero done and initialization all
reported `@Stmt.read: missing successful observation`. The first
indexed requests on these paths are the edge at `4*p+2+b` for
install, redirect and nonzero done, the length at `4*p` after the
explicit edge for direct and split, and the initial length at
`4*last`. All are reads of `xs` on the entry heap `h`. There is
no intervening write. The selected rule takes `k` and a proof of
`k < 4*(f+2)` and returns `a.getD k 0`. No store or postcondition
was changed. The failed run cannot certify axioms.

## Bound versus entry diagnostics

On install, leaving `entry` opaque but providing the two inequalities
`4*p+2+b < 4*(f+2)` and `4*p+1 < 4*(f+2)` as local facts sufficed.
On split and initialization, just `simp only [entry, view_symm_apply]`
before the invocation sufficed, with no added inequalities. Redirect
passed with both adjustments. Direct and nonzero done, unchanged in
that probe, still stopped at reads. This distinguishes matching an
available bound by conversion from deriving one by arithmetic when
the program index still contains entry projections.

A single `simp only [entry, view_symm_apply]` before `cases walk`
and another at initialization passed throughout with the local edge
equations intact. As a separate test, replacing each edge equation
by `subst q` from `found` reached the second length load on both direct
and split, then stopped. The split residual is a read immediately
followed by adding one to the earlier length and comparing lengths.
The indexed address there is four times the raw edge value. The walk
bound after substitution is on `arc a p b`, while the read payload
is `a.getD (4*p+2+b) 0`.

## Initial consumer choice on r74-indexed

Unfolding `arc` in `found` before substituting let the indexed reads
continue, but the original split rank proof then left
`¬arc a p b = 0`. Keep the mathematical edge name `q` instead. In
direct and split, `loaded` still proves the concrete edge equation
from `found` and one application of `seen.read`. The lookup gives
that equation priority, so the two length reads use `p` and `q` and
the copy can use `qlt` at the link and both outgoing cells.

The remaining read sites use the one selected rule `seen.read`.
Install and redirect each get the edge and predecessor link.
Nonzero done additionally passes `stop.resolve_left zero`. Root and
zero done keep plain `source_path` since they have no read. The author
still chooses whether `p = 0`. Initialization still exposes
`old := ext.old` for the actual last row. Each entry uses the generated
view theorem once. This is the remaining manual coordinate step.
There are no new helpers, no per-site bounds for inferred reads and
no expansion of table definitions in the consumer. All successful
stores, intermediate heaps, walk witnesses and decreases are unchanged.

## Refusal check and axioms

In a scratch install branch after obtaining the successful store,
withhold `bit : b < 2` behind a `True → b < 2` implication and clear
the original fact. The path stopped at the edge read.
`fail_if_success source_path +reads using [seen.read]` passed at that
point. Providing the saved bit proof with the rule resumed the same
path and reached the original next-walk witness. Neither the store
nor `seen.room` supplied the missing index argument.

The joint scratch proof and this control each passed. In both checks
`#print axioms` on `round`, `certificate` and `extend_total` reported
only `propext`, `Classical.choice` and `Quot.sound`.

## Final consumer on r74-address

The initial two files compiled separately with entry normalization.
After the public address projection update, the full scratch proof
passed again with both `simp only [entry, view_symm_apply]` steps
removed. The Windows sources now match this latter proof. No projection
hint or replacement adapter is present. The two local `loaded`
equations still identify the edge through `found`. All other loads
are inferred from `seen.read`, with `stop.resolve_left zero` still
selecting the nonzero done exit. No positive path produced a blocked
read trace, including initialization and the copy before its six stores.

The same missing-bit control without entry normalization stopped at
the read, rejected a fresh attempt without the bound, and resumed
after restoring it. The successful proof and control again reported
only `propext`, `Classical.choice` and `Quot.sound` for all three
declarations.

# R28 · Local read ranges

## Design and ownership

The range pass specializes local evidence at one successful natural read.
The history pass owns traversal and the consumer owns bound selection.
Neither operation belongs in this interface. This slice prioritizes frames
and fact reuse within the round's 25/25/20/15/10/5 allocation.

Previously a matching contract ended the search. A caller needing another
bound had to specialize that contract manually or recover an array index
and element from the observation. Collect every matching contract, then
join observations with pointwise bounds across the full context. Keep one
proof per definitionally distinct endpoint. Preserve the old first result.

Check both evidence orders, duplicate endpoints, unrelated arrays, wrong
views and heaps, and isolation of unresolved metavariables in WSL scratch.

## Interface and checks

`Ram.LanguageCompiler.ReadFacts.deriveAll (loaded : Lean.Expr)` returns
`Lean.Meta.MetaM (Array Lean.Expr)`. The set of conclusions is independent
of declaration order. Within each source of evidence the proof order may
vary. `derive?` returns the first element if present. The two existing
proof lemmas still perform all specialization. No program adapter is needed.

The module compiled with the pinned toolchain under the shared lock.
Lean scratch proofs checked the following cases through standard input.

| Local evidence | Result |
| --- | --- |
| Two read contracts and two pointwise bounds in two orders | Four conclusions, all used in a conjunction |
| Additional duplicate endpoint `A + 0` and an unrelated array | Still four |
| Two observations with separate array bounds and no contract | Both conclusions used |
| Other heap or view, unrelated array, wrong left side | Empty |
| Unassigned proof or view | Empty, both metavariables remained unassigned |

The probes also checked each proof term and compared the compatibility
result with the first candidate. Negative cases produced unused-hypothesis
and unused-tactic warnings. The private cache lacked the source for
`ReadBound.lean`, so checking the concurrent callers remains integration work.

Authors still establish the successful read and either the universal
contract or actual contents and a pointwise bound. The recognizer expects
the existing quantified forms with a strict upper endpoint independent
of their binders. It does not derive arithmetic consequences, move facts
between heaps or certify a budget. A useful next check is whether callers
can reuse a later candidate across a write when the first one is too weak.

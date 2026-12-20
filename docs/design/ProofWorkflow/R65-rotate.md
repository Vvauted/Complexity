# R65. Inferred budgets for two in-place rotations

## Design and ownership

The rotation author owns `Splay/ResourceBasics.lean`. The guide author
owns the proposed uniform paired projection. The recursive caller stays
with the coordinator for the initial check. This exercise checks composition and retention
of the original instruction and nesting bounds.

Each rotation reads a child and a middle link, stores two links and
returns the new root. The two slots in `Implementation.program` have
the same parameter types. They must be checked independently even when
their charges happen to agree. The new public `rotateRightBudget` and
`rotateLeftBudget` use `function_budget%` on their own identifiers.
The original cost theorems now use the matching `price.property` and
the original depth theorems use `nesting.property`. No proof restates
instruction counts or needs a private adapter.

## Compatibility and refusal checks

In isolated scratch Lean proved both inferred prices equal to
`rotationBodyBound` by `rfl`, and both inferred internal depths equal
to zero by `rfl`. The maximum of the two actual `callCost` expressions
at their respective inferred prices was definitionally equal to
`rotationCallBound`. The public formulas were left unchanged.

The proposed `FunctionBudget.property` was tested at the type level
using the existing two projections with `WorkDepth` imported in scratch.
For each budget the explicitly typed pair with domain `fun _ _ => True`,
work `fun _ _ => budget.price.val` and depth
`fun _ _ => budget.nesting.val` filled the corresponding existing
`rightPair` or `leftPair` statement by `exact`. No rewriting was needed.
This checks the proposed type, independently of the new declaration.

Passing the other rotation's pair failed in both directions. Direct
application of each cost proof to `rotationBodyBound - 2` failed too.
Lean also verified by decision that neither inferred price fits this
reduced allowance. This rejects dropping initialization from the
certificate. It does not assert a lower bound for arbitrary executions.
The outer entry frame, totality, word ranges, capacity and recursive
search allowance remain separate obligations.

## Validation

The migrated source matched the tested version. Both the projection
probe and the full module with its own imports passed without Lean
warnings under the exclusive slot 2 lock in private WSL scratch using
the pinned public path, `LEAN_NUM_THREADS=1` and
`lean -j2 ResourceBasics.lean`. Scratch `#print axioms` for both
budgets, both cost and both depth theorems and the empty-tree cost
and depth theorems reported only `propext`, `Classical.choice` and
`Quot.sound`. The node-count comparison used only `propext` and
`Quot.sound`. This first check preceded the recursive caller migration.

## Recursive caller after R64 clearance

The new public `FunctionBudget.property` has the proposed type. In the
full R64 proof, removing `rightPair` and `leftPair` and passing the two
properties directly with the original simplifications failed at the
`ram_source_bounds +local` line. Lean reported
`maximum recursion depth has been reached` before printing any arithmetic
residual. The same failure occurred with just the two price equalities
and separately with just the two depth equalities. No change of limits
was attempted.

Using both sets of local `rfl` equalities closed the proof. Each price
projection simplifies to `rotationBodyBound` and each nesting projection
to zero. The original charge comparisons already use those expressions.
The candidate list now contains `rotateRightBudget.property` and
`rotateLeftBudget.property`. The two private pairs are gone. No
replacement adapter or unfolding of the budget definitions was needed.
The induction, progress inequalities, domain, price formulas and depth
allowances are unchanged. The successful scratch probe used the public
R65 build before applying this change to the authorized caller.

The complete migrated `Examples/Language/SplayWorkDepth.lean` passed
the locked slot 2 WSL check without Lean warnings. Scratch
`#print axioms` for `splay_workDepth_at`, `splay_costBound_of_workDepth`,
`splay_depthBound_of_workDepth`, `splay_costBound_at` and
`splay_depthBound_at` reported only `propext`, `Classical.choice` and
`Quot.sound`.

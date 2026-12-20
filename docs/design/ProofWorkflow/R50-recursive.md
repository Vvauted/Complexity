# R50 recursive call inputs and guards

## Design

Test recursive inputs separately from compiled comparisons so a missed
branch cannot be mistaken for a missing callee premise. Keep the paired
work and depth theorem, the representation domain, budgets and elaboration
limits unchanged. A read fact must refer to the heap of the recursive
call. Simplification of mathematical search depth is a separate obligation.

## Recursive inputs

In the isolated WSL copy of `Examples/Language/SplayWorkDepth.lean`, import
`Complexity.Computability.Ram.Compiler.Language.CallInputs` and replace
the final context-wide `simp_all only` with `all_goals ram_call_input`.
Keep all guard evidence for this probe. The author still opens the initial
argument pack, extracts root and child reads from the representation,
selects the recursive and rotation contracts, and proves search progress
and layer room. The final step no longer lists the generated argument
packer, environment projections or successful-read injectivity. No new
helper or premise was needed.

With the shared pinned `LEAN_PATH`, `LEAN_NUM_THREADS=1` and the first
exclusive build lock, `lean -j2 Examples/Language/SplayWorkDepth.lean`
exited 0 with no residual goals at the original 800000 heartbeat limit.
The scratch-only `#print axioms Complexity.Language.Examples.Splay.splay_workDepth_at`
reported `[propext, Classical.choice, Quot.sound]`. This check isolates the
input solver and does not establish that any guard hint can be removed.

## Combined check

With the public guard update, remove all local opposite-comparison facts
from the compiled branches. In particular, the right-left case no longer
needs an explicit exclusion of the right child test to use the left
grandchild's contract. No branch adapter, extra premise or alternate
contract is needed. The actual read equalities from the represented heap
and the comparison evidence from `splayInduction` remain in scope.

The mathematical `searchDepth` tests left before right at each node.
Keep `Nat.not_lt_of_gt` only inside the progress proofs' `simp` lists
for right turns at the child, root or both. These proof terms are local
to the inequality and cannot help the subsequent `ram_source_bounds`.
The other author obligations described above remain.

The entire combined file passed the same locked WSL check with the
updated shared modules and the original limits. Lean exited 0 without
diagnostics. The scratch-only `#print axioms` for `splay_workDepth_at`
again reported `[propext, Classical.choice, Quot.sound]`. Neither R50
probe left a failing obligation. This check covers the paired resource
consumer, not the independent order tests or the shared build.

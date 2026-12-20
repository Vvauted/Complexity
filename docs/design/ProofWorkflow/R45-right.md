# R45 right-going splay cases

## Comparison plan

The 25/25/20/15/10/5 reference puts frames, evidence reuse and call
composition first. This client tests those priorities at existing recursive
calls. The library author supplies the generic and tree changes. The right
client keeps both search arguments, implementation equations, rotations and
all premises. Compare a direct right-left proof before migrating either case.
Use the right-right chain to check transfer through another rotation.

## Baselines and cost

I saved the original Windows file and checked each case separately with its
original imports. The public WSL update was already announced before I saved
the probes. These runs use the updated pinned path. R44-tree supplies the
historical comparison. Each row counts all nonblank proof lines after
`:= by` and characters after trimming each line, excluding line endings.

| Proof | Lines | Characters |
| --- | ---: | ---: |
| Original right-right | 90 | 4153 |
| Original right-left | 86 | 4265 |
| R44-tree direct right-left, historical | 75 | 3868 |
| Direct right-left | 73 | 3811 |
| Direct right-left with typed congruence | 72 | 3777 |
| Migrated right-right | 61 | 3033 |
| Migrated right-left | 59 | 3118 |

The direct control uses `Tree.inorder_right_subset`, inferred child
uniqueness, the original representation directly and two in-place footprint
rewrites. Keeping a typed whole-tree equality lets `congrArg` close it
directly. The last comparison saves 13 lines against that control.
The original and migrated bodies together across both branches cost
176 and 120 lines respectively. The complete client costs 227 and 172
physical lines including the header, imports, comments, statements, blank
lines and every local fact. Trimmed character totals are 10554 and 8330.
There are zero extra client declarations or private adapters. Charging both
entire shared modules once adds 47 lines for Heap.Change and 89 for
Heap.Tree.Change at review time, giving 308 lines with this client alone.
Existing parent and rotation proofs remain shared dependencies throughout.

## What changed

Each caller packages the recursive representation, trace inorder law and
physical frame once. The tree contracts combine the actual link write,
parent representation and widened support. Rebuilding without a write still
requires root equality. Right-right also uses the existing `Rep.node_iff`
to expose reads without duplicating parent hypotheses. The first left
rotation feeds both outcomes. Its generic result transports uniqueness with
`first.preserve List.Nodup unique`. The second rotation composes directly
with `first.trans ⟨finalRep, Tree.inorder_rotateLeft _, finalFrame⟩`.

Right-left keeps ordinary frame composition on the empty path because the
supports coincide after substitution. Otherwise the right rotation changes
the child root. `Change.replace_right rotated` consumes the generic composite
by definitional equality and supplies the real parent write. The last left
rotation again uses `.trans` and `.frame`. No extra rotation lemma or
representation adjustment was needed. Both proofs retain explicit initial
uniqueness, three buffer separation facts, actual read and write results,
nonzero and emptiness reasoning, branch evaluation, focus, depth and trace
construction. The change contract supplies no execution or resource bound.

## Checks and failures

Scratch was `~/complexity-loop-night/agents/r45-right`. Each Lean invocation
used the public `lake env printenv LEAN_PATH`, `LEAN_NUM_THREADS=1` and
`flock "$HOME/.complexity-loop-second.lock" lean -j2` on one file at a time.
`OldRR` and `OldRL` passed separately. `Direct`, `Compare`, `Candidate` and
the recopied Windows source `Final` passed. Each has a matching scratch log.
Every successful `#print axioms` for the original names reported only
`propext`, `Classical.choice` and `Quot.sound`. No migrated proof imports
an old case. A diff of both declaration headers through `:= by` was empty,
as was the candidate versus final source diff before scratch checks.
The client passed `git diff --check` with a Windows line-ending warning.

An initial shell quoting error and a truncated heredoc were corrected before
checking the candidate. The first manual extraction dropped a type line.
`Short` lost the tree expressions needed by equality transport and footprint
rewriting when both congruences were untyped. `Tight` left an extra tactic
introducer. `Compare` kept the explicit types. The first negative probe
misplaced `clear` inside an obtain. The corrected `Separation` probe removes
only `leftRight` locally at the child replacement and attempts assumption.
Lean rejected that application with precisely `left.Disjoint right` open.
Failed files are excluded from the axiom results. Shared builds and broader
integration remain with the coordinator.

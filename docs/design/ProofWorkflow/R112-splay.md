# R112 · Splay

## Shared proof

The old source and resource proofs both selected the two-edge descent
from `splayInduction`. The launch then supplied the two endpoint theorems
independently. The [source proof](../../../Examples/Language/Splay/Correctness.lean)
now proves a callable `SplayTotal` at each mathematical tree, with an
independent observer on the same descent. `certified_fold% via` uses
`branch_steps%` and the existing `splayInduction`. Its source steps receive
only the source hypothesis at each recursive premise. They use
`FunctionTotal.evidence` at the selected grandchild and the current heap.
The successful equation, trace, output representation and cell frame
thus come from one child invocation. The rotation proofs still perform
the actual reattachment and establish the mathematical trace. The source
projection selects the contract itself as the observation.

The [compiled observer](../../../Examples/Language/SplayWorkDepth.lean)
retains the current source contract and uses the selected child's work
and depth via `ih.2`, search progress and compiler charges. The generated
handler introduces the child certificate and then the parent certificate.
The source cases received exactly the expected binders. Its bounds require only
the represented entry in `splayCostPre`. Source totality requires distinct
identifiers and separated views. A resource-only caller cannot assume
a successful child on that weaker domain. Source correctness alone
uses no compiler, word width or resource assumption.

## Full consumer

`Complete.splay_tree` uses `run_with_space`, then `splay_execute_within`
at each entry. Both the single invocation and the sequence now use
`splay_execute_at` at any sufficient depth. The retained `Within` evidence
belongs to the same charged invocation. The sequence derives both time
estimates from one telescoping calculation by bounding the initial
potential and dropping nonnegative final credit. Width, capacity, the
access lemma and the search-specific inequalities remain explicit.

## Controls

An empty tree with coincident nonempty views satisfies representation
and violates the source input contract. The checked controls reject substituting
the output heap for the input, applying a contract with only representation,
and taking an arbitrary launch depth to be the required depth by reflexivity.

The first version used a second list of `branch_case` handlers. The
generated fold removes it. A default-limit probe of the joint resource
proof reached the 200,000-heartbeat limit. Separating the turns worked
but repeated their signatures. The final proof keeps the original
single block and the pre-existing scoped `maxHeartbeats 800000` for
the joint work and depth proof. `program_rangePreserving` retains its
original scoped `maxRecDepth 2048`. Neither limit increased.

## Verification

The coordinator's WSL build `r112-tree1.log` completed all 2,416 jobs
through `Examples.Language.Splay.Complete.Result`, including correctness,
work and depth, launch, sequence and physical space. The five Windows
Lean files match the submitted versions. The locked stdin check
reported only `propext`, `Classical.choice` and `Quot.sound` for
`splay_eval`, `splay_certified` and `splay_execute_at`. The mathematical two-level induction
and the four rotation proofs remain explicit. The new fold shares their
descent and does not derive machine costs from the final search result.

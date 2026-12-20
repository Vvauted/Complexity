# R43 transfer between borrowed views

## Design and baseline

The compiled entry of `Transfer.copyIf` receives two natural-word views,
two indices and a threshold. The program reads the first view and conditionally
writes the second. Arbitrary borrowed offsets and overlap are allowed. No
separation assumption contributes to the launch. The source observation
provides contents, the destination only validity. The host supplies the
read bound on its array and the write bound on the destination length.

Compare `launch_arguments` and `launch` on the same statement. The old proof
uses `HeapRep.view_length_lt` for each view plus `Contents.size_eq` before
`ram_arguments`. Let arithmetic handle the indices in the baseline too.
The trial is based on the proposed grammar and public interfaces alone.
The 25/25/20/15/10/5 reference puts the emphasis on reusing memory facts
to prepare calls.

## Comparison and remaining evidence

The locked baseline passed before adding the tactic import. Both entry
theorems take identical input. Five proof lines become one
(`ram_launch capacity, memory`). This removes launch assembly, the two
length derivations and explicit size transport without a private helper.
Both versions already infer both index ranges by arithmetic. Neither
version supplies contents, destination validity, represented memory,
capacity, legal positions or a range for an independent threshold.
The launch conclusion alone says nothing about index safety, termination
or the heap after the write.

## Blind trial, failures and checks

The first trial passed on arbitrary abstract views. For two literal views
into one object at offsets `a + 1` and `b + 1`, the raw hypothesis
`j < n` left `j < 2 ^ w` before the sibling goal. A scratch replay with
the old argument tactic left exactly that goal too. One `change` spells
`n` as the destination's length in the hypothesis. This is the only
extra adaptation in the literal case. It adds no evidence. Normalizing
projections of literal descriptors would remove it.

Clearing either current observation while retaining both stale observations
failed to close the launch. Clearing threshold fit also failed. Restoring
all three closed the identical goal. With indexed legality proofs supplied
through `using`, the remaining goal was precisely the incoming word fit and
was resumed with `fits k`. The literal case supplies that indexed proof to
the tactic and checks the sibling target before solving it explicitly.

Unused stale-control names and redundant goal-count guards caused initial
linter warnings. The final locked scratch check passed without Lean warnings.
A separate scratch `#print axioms` check found only `propext`,
`Classical.choice` and `Quot.sound` for `launch_arguments` and `launch`.

## Final public build

The coordinator confirmed the main Lake build. With the public tactic
including read ranges, the complete LaunchViews file passed again under
the lock without Lean warnings. The scratch probe importing the shared
LaunchViews module confirmed the same three axioms for both theorems.
Removing only the literal descriptor `change` in scratch still left
`j < 2 ^ w` at that revision. These tests
exercise Contents and Valid. Successful reads are covered separately
by LaunchReads.

## Reducible projections

Before `lengthFacts`, a separate scratch abbreviation for a view with
offset `a + 1` and length `n + d` also left `j < 2 ^ w` given
`writable : j < n + d`. Restating that bound through the projected length
passed, matching the literal descriptor baseline.

With the published `lengthFacts` revision both cases passed directly.
Removing `writable` from the abbreviation case still prevented closure.
The manual `change` was removed from LaunchViews. Its final locked build
passed without Lean warnings, including the sibling and stale-heap checks.
The scratch axiom check of the updated source again reported only
`propext`, `Classical.choice` and `Quot.sound` for both public proofs.
The caller still supplies the mathematical inequalities and incoming word fit.

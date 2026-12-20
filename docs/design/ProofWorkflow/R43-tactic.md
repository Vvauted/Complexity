# R43 represented launch tactic

## Baseline and design

The R42 mutation series has the current contents, a heap representation,
capacity and caller-supplied legality and scalar fit. Its launch proof
projects validity, obtains the descriptor bound, compares a legal index
to that bound, specializes offer fit and assembles three fields before
`ram_arguments` handles the environment. Even with `ram_arguments` doing
the comparison by arithmetic, the author still supplies the length fact,
specializes both hypotheses and constructs the launch.

## Author work

Import `Complexity.Computability.Ram.Compiler.Language.LaunchTactic`.
Use `ram_launch capacity, memory using [legal i hi, fits i hi]` or omit
the optional list when the facts are local. The constructor checks the
two supplied fields. Direct observations on the represented heap give
length bounds via `HeapRep.view_length_lt` and model size equations via
`Buffer.Contents.size_eq`. The existing `ram_arguments` handles the tuple
and arithmetic. One scan of local declarations and the supplied facts
replaces per-view projections. No unfolding of client programs, lookup
by client name or separate solver is needed.

The caller still supplies capacity, memory, view evidence, scalar facts
and any nontrivial arithmetic. Source safety, disjointness and termination
remain independent. The optional proofs and derived facts are temporary.
An unsolved range can be resumed in the original context. A stale view
cannot be projected through a different heap.

## Successful reads

The pointer-following study supplied a case with no explicit validity
or contents. For a direct `heap.read view i = .ok value` at the represented
heap, the private `readRanges` rule eliminates the read once for validity
and the legal input index. It uses the same capacity for the descriptor
bound and the actual memory representation for the loaded scalar bound.
The caller avoids those three projections. A forwarded natural still
needs independent evidence to justify a subsequent access. The tactic
does not search inside arbitrary predicates or rewrite reversed equations.
Project a direct observation explicitly when needed. Environment shapes
are limited to those supported by the existing `ram_arguments` entry.

## Failures and validation

The initial view-only version compiled and passed its independent tests
before adding reads. The first read version failed because the previous
imports did not expose `Heap.read_eq_ok_iff`. Importing the focused
`Complexity.Language.Heap.Frame` module fixed this without an arena import.
An unused negative-test binder warning was resolved in the scratch test.

Locked WSL Lean checks passed on the final source and on two separate
scratch groups importing the public compiled module.

* Five base proofs checked contents and model size with 16 unrelated
  view hypotheses, local validity, supplied evidence, omission and empty
  lists, one or three resumable obligations and sibling preservation.
  Mismatched capacity or memory, non-proofs and unresolved placeholders
  were rejected. Stale contents left the descriptor bound open. Temporary
  facts were absent from the resumed goal and its sibling.
* Four read proofs checked local and supplied successful reads, stale
  heap rejection and an independent scalar obligation. No claim of a
  legal next index was required or derived.

Scratch `#print axioms` on each of the nine resulting proof terms reported
only `propext`, `Classical.choice` and `Quot.sound`. The coordinator also
reported successful public builds of LaunchViews, LaunchReads, OfferSeries
and OfferPrefix. No pending local proof work or runtime cost claim.

## Literal descriptor follow-up

The first public version left an index fit goal for a literal length
`n`, a sum `n + m`, and the second of two overlapping views with distinct
offsets. Arithmetic treated the projected length as a separate atom.
`lengthFacts` retains the original checked inequality and offers the
same proof at a definitionally equal type only when reducible weak-head
normalization changes the length. This is confined to derived descriptor
bounds. It preserves comparisons against the original projection and
does not normalize the context or inspect the called program.

All three reproducers passed without restating legality. The transfer
author removed the literal `change` in LaunchViews and confirmed the
updated file passed, including rejection without the needed inequality.
On the final public module, separate locked scratch runs passed the five
base, four read and six projection proofs. The latter include direct
contents and successful-read bounds and a residual scalar with sibling
and temporary-fact checks. All fifteen axiom queries reported only
`propext`, `Classical.choice` and `Quot.sound`. Keep this local rule.
It removes the conversion without generalizing arithmetic search.

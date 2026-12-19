# R25 · Online suffix automaton math

## Design and split

Use reversed binary words. A state is the set of end positions counted from
the right (zero is the current end). Take the distinct classes of all
suffixes, longest first, including the empty suffix. Appending c sends
a class S to the old endpoints whose preceding distance d+1 belongs to S
and whose letter at d is c. A missing transition has empty image.
A nonempty new suffix has precisely this old image shifted one place and
augmented by zero. Hence *all* new suffix states are covered by root and
the images of old suffix states. This is to be proved from occurrences.

Charge an initial walk of missing transitions and, on a split, the
following run targeting the same old class. Removing each whole run
from the domain costs at most one distinct image. Together with root
this gives a budget of three per append after retaining the new chain
depth. Telescope on binary words. Expose a bound for actual lists of
visited states as well as semantic walks. The source author owns
instruction costs, representation, allocation and reachability. The
math proof should require no estimated costs or amortization hypotheses.

## Checked mathematical boundary

In `Examples/Language/SuffixAutomaton/Amortized.lean`, all declarations
are under `Complexity.Language.Examples.SuffixAutomaton.Endpos`. The
separate namespace avoids collisions with table projections and walk
constructors. No public library changes.

* `edge_ends` proves well-defined extension for *every* representative.
  `append_ends` and `chain_cover` derive the one-step image cover.
  `chain_ordered` derives inclusion order from prefix order.
  `target_not_in_tail` rules out the target on the remaining path.
  If the opposite held, the source class would contain zero and every
  successor, violating the input boundary. `same_target_between` gives
  contiguity by inclusion.
* `Walks.charge` counts a cover list consisting of root, the promoted
  missing image, the promoted redirect target and the mapped tail.
  Distinctness on the left gives a cardinality bound even if the cover
  on the right duplicates entries. Empty runs still get a slot.
  No cardinality estimate or potential change is a premise.
* `History.charge` handles any initial reversed text w and chronological
  stream cs. The sum of installations and redirects plus final depth
  is bounded by initial depth plus three times the number of appends.
  From empty, the initial root cancels against final positivity.
  `linear` builds the history for the actual mathematical scans without
  a validity premise. The scan stops at the first different transition.
  A link with matching length skips redirects. Otherwise it retries the
  current row and counts every equal target before the first difference.
  `maxLen`, sets and lists are mathematical observations. Computing them
  by enumeration is not an implementation or a constant-time primitive.
* `History.work_le` converts an independently justified per-append and
  per-update cost expression to a linear coefficient. It gives no prices.
  The initialization round, failed tests, exit, payload copies, clone
  control, final links and guard overhead all need actual compiler charges.
  The binary row has two outgoing slots. A variable alphabet would require
  charging the copied slots. No time theorem here covers table allocation
  or driver work.
* `Walks.of_rows` consumes the shape of the old-row visit partition and
  path/transition observations. Null must denote the empty class.
  The missing implementation invariant is preservation of these labels
  for the next path after each actual table mutation, including clone and
  split links. This module does not infer that invariant from reachability.
  `History` can consume a different labeling for each step.

## Proof labor and failure record

The first pass had no private compiler adapters. `ordered_inits` is a
local mathematical lemma. The public `Walks.of_rows` adapter does real
work. Lengths introduced by the row partition have to be carried through
three list maps. The two target equations each require pulling a state
back through membership, proving membership in the entire path, applying
the transition observation and specializing the old row equality.
A general transport rule for observations over a partition could avoid
replaying this reasoning. It cannot infer which row denotes which class.

`scan_spec` proves partition, agreement and first mismatch once.
`updates_walks` uses that result twice but still decomposes the pair,
splits the first remainder and branches on the length test to rebuild
an existential partition. `Walks.charge` expands old membership through
both append nodes again to insert the three cases into a list cover.
This is mathematical list bookkeeping, distinct from the genuine
end-position identity and choice of potential. `totals_history` and
`History.charge` separate trace construction from additive accounting.
No progress or scan termination proof is repeated in the latter.

The initial probe found no `List.pairwise_inits`. Induction plus
`List.Pairwise.sublist` worked. Reversing deduplicated classes needed
`List.nodup_reverse` in place of the unavailable field `.reverse`.
The first scan composition failed because the empty split still had an
append and simplification reduced two equalities to True. In the row
adapter `List.length_map` required an explicit function argument.
The retained negative example rejects charging one installation and one
redirect on the single empty-word row. Without disjoint visits that row
could be reused. The positive theorem still allows empty or nonmaximal
walks, deliberately covering every prefix of the actual visits.

## Split criterion and measurements

`Combinatorics/Split.lean` imports the checked amortization result.
`first_hit` proves the exact threshold in the old target. A longer
suffix would have a predecessor class on the old chain. It cannot be
in the missing prefix. On the tail, inclusion and common-prefix order
force equality with the first hit's source class, contradicting
maximality. In the other direction the common old occurrence makes
every shorter representative a prefix of the extended one in reversed
coordinates. `clone_split` exhibits two old representatives with different
new endpoint membership. `scanned_split` instantiates this at the actual
first cut and proves at least one redirect. This argument is independent
of the upper bound, which also applies if an equal-target walk stops early.

Private `prefix_compare` uses two take equations. Probes found neither
of the proposed IsPrefix length-comparison fields. Private `length_le`
turns nonemptiness into a witness and an occurrence length bound using
`List.length_drop` after `List.length_drop_le` failed. The same length
bound and witness go to both greatest-element lemmas. `first_hit`
re-establishes old chain membership from a path partition to use
`zero_mem`, then projects the same order through an append and cons as
`target_not_in_tail`. Packaging current-row membership and residual
order together would remove both destructurings.

Proof LOC counts nonblank theorem and example declarations including
signatures and proof bodies. Definitions, imports and comments excluded.

| File and stage | Proof LOC |
| --- | ---: |
| Amortized, occurrence and chain | 40 |
| Amortized, remaining path and equal targets | 32 |
| Amortized, root and depth | 6 |
| Amortized, row partition adapter | 18 |
| Amortized, image compression | 23 |
| Amortized, telescoping | 14 |
| Amortized, scans and negative example | 42 |
| Amortized, counter fold | 5 |
| Amortized, cost conversion and stream result | 13 |
| Split, comparison and maximum | 22 |
| Split, first-hit threshold | 47 |
| Split, split witnesses and scan specialization | 24 |

Both modules checked with direct locked WSL Lean -j2 under the pinned
environment, one process at a time. The final checks exited zero.
Axiom reports on `History.work_le`, `Walks.of_rows`, `linear`,
`target_not_in_tail`, `History.charge`, `clone_split` and
`scanned_split` list only propext, Classical.choice and Quot.sound.
The separate Bridge module uses the row adapter in its source. Its check
belongs to the representation author. No full build or aggregator edit.

The reference allocation gives 25% to mutation and frames, 25% to
proof reuse, 20% to calls and costs, 15% to control flow, 10% to growth,
width and space, and 5% to diagnostics and docs. This mathematical
assignment concentrates on trace reuse, scans and potential accounting.
It supplies no measurement of compiler ergonomics or physical memory.
The next invariant needs off-path transition observations because the
next suffix path can include a previously off-path target. An old-path
partition alone cannot recover those slots.

## Global invariant follow-up design

The bridge's path observation omits off-path arcs. Use a total word-to-ID
function. Zero denotes all absent words. Positive IDs agree exactly on
equal old end sets. A split class has two old representatives with different
membership at the new endpoint. Prove uniqueness by nesting prefixes in a
common occurrence. Keep old IDs except the newly present words (fresh)
and the gaining part of that one class (fresh + 1). Retain length maxima,
two transitions and the suffix link on each active ID. It suffices to
observe links at pairs of adjacent prefix lengths with unequal classes.
In reversed coordinates the shorter word drops the last letter. Recover
the full chain by induction and expose local update equations separately
from the obligations on array writes. Keep earlier checked modules intact.

## Ready to dispatch · concrete fields to Writes

Use `Examples.Language.SuffixAutomaton.Combinatorics.Rows` and
`open Complexity.Language.Examples.SuffixAutomaton.Endpos`.
Define `view a : View := ⟨len a, link a, fun i b => arc a i b.toNat⟩`.
The concrete integration task is the following implication (implicit
binders as appropriate). Statements in Rows.lean are stable.

```lean
(h : Rows w f num (view a))
(path : Represents a (num w) f w ps label)
(labels : ∀ u, label (num u) = ends w u)
(ids : ∀ u, ends w u ≠ ∅ → (num u ∈ ps ↔ u <+: w))
(run : Extension a (num w) f c.toNat out next i r) :
∃ x, Cut w c x ∧ next = limit w c f ∧ Writes w c f num x (view a) (view out)
```

I own deriving path/labels/ids from Rows. The other author should own
the above implication in their own module. I will expose a generic path
predicate with the same constructors as Bridge.Path, convertible by
induction. The pointwise `Rows.edge_update h cut old` expands Writes.go.
`Cut.split_eq cut h.toIndex` expands Writes.up. `Cut.exhausted` supplies
x = [] at root. `Cut.hit` takes the labeled path split, misses and
nonempty image, and returns x, the cut, x.length = maxLen w p + 1 and
ends w x = edge w c p. Use `divides_iff` for split/direct, `Cut.only`
for uniqueness, `Rows.size_eq` for maxLen, `Index.cut_id` in the split.
`Rows.step h cut writes` gives the new Rows and `Index.fresh` the new last.
No dependency on a particular raw table layout in my modules.

## Stable path interface for integration

Import `Examples.Language.SuffixAutomaton.Combinatorics.Active`.
The statement in Endpos uses Bridge.Path as a parameter. Supply
`h.path (Path a f) Path.nil (fun lo hi lt rest => Path.cons lo hi lt rest)`
where h : Rows w f num (view a). Then destructure the conjunction.
The first eight fields give Represents in order, the last two are
the extra hypotheses for the table author's result.

```lean
theorem Rows.path (h : Rows w f num a) (P : Nat → List Nat → Prop)
    (nil : P 0 [])
    (cons : ∀ {p ps}, 0 < p → p < f → (∀ s ∈ ps, a.size s < a.size p) →
      P (a.up p) ps → P p (p :: ps)) :
    ∃ (ps : List Nat) (label : Nat → State),
      0 < num w ∧ num w < f ∧ P (num w) ps ∧ a.size (num w) = w.length ∧
      label 0 = ∅ ∧ ps.map label = chain w ∧
      (∀ c : Bool, ∀ p ∈ ps, edge w c (label p) = label (a.go p c)) ∧
      (∀ c : Bool, ∀ p ∈ ps, a.go p c ≠ 0 →
        a.go p c < f ∧ a.size p < a.size (a.go p c)) ∧
      (∀ u, label (num u) = ends w u) ∧
      (∀ u, ends w u ≠ ∅ → (num u ∈ ps ↔ u <+: w))
```

`initial_rows` requires size 1 = 0, up 1 = 0 and go 1 b = 0 for both bits.
It yields Rows [] 2 seed a. Use `start.root` for the initial last.

## Checked global numbering and row induction

`Combinatorics/Index.lean` proves `refine_ends` by inspecting endpoint
zero and every successor. `trapped` and `Divides.unique` give uniqueness
of the split class. `start` and `Index.step` establish the ID equivalence
on all words, including absent words and the empty representative.
The split test `divides_iff` uses the previously checked first-hit threshold.

`Combinatorics/Cut.lean` gives `Cut.exhausted`, `Cut.hit` and
`Cut.only`. The new suffix immediately before the first absent length
must be the cut (`Cut.boundary`). A shorter old class at an adjacent
change of class cannot itself be a gaining split representative
(`shorter_stable`), by sandwiching at a common occurrence.

`Combinatorics/Rows.lean` proves `initial_rows` and `Rows.step`.
The maximum representative always keeps its old ID. It witnesses the
unchanged row length. The cut witnesses the clone length. The new whole
word witnesses the fresh length. The link proof separates a new absent
length (fresh points to cut), a newly separated old pair (target points
to clone), and an old boundary (unchanged link or its clone copy).
Old transitions out of a split class agree for both parts since prefix
membership of b :: u depends on b = c and occurrence at zero in the old
text. `Rows.edge_update` makes the selected-column guards explicit.
Copying the post-installation payload matters. The potential proof
supplies no row observations.

All these modules passed direct WSL checks. Axiom probe results were
propext and Quot.sound for `start`, `Rows.growth` and `initial_rows`.
The probes for `divides_iff`, `Index.step`, `Cut.hit`,
`shorter_stable`, `Rows.edge_update` and `Rows.step` each gave propext,
Classical.choice and Quot.sound. Diagnostic commands are removed from
the delivered sources. Checking is per author, with no aggregate build here.

## Checked path recovery

`Combinatorics/Active.lean` passed on the first locked direct check.
`Rows.path` has the exact signature above. Its axiom report is propext,
Classical.choice and Quot.sound. The abstract cons argument handles
the concrete Path constructor without rebuilding a second inductive path.
`Rows.shorter` proves strict shortening from a shared occurrence and
the maximum witness. `active` adds one letter on the right and keeps the
path unchanged for an equal ID. At a new ID the old path is exactly
the link tail. Thus the first strict change in suffix lengths determines
the link. The row observations after the step suffice for the next
represented path, conditional on the independent table-to-Writes proof.

## Additional recurring labor and measured size

Using the same proof-LOC convention the follow-up adds 138 lines for
Index, 82 for Cut, 176 for Rows and 142 for Active. This includes
statements. In particular the 538 lines are not all algorithmic math.

* The old threshold argument in `first_hit` restricted the conclusion
  to one class. `Cut.hit` had to project chain membership through the
  same split again for arbitrary old factors. The stronger extremum
  would be a better shared intermediate contract. The private
  prefix comparison in Split also had to be re-exposed in Index because
  the already checked module was frozen.
* `Index.advance_same` needs both directions of equality and repeats
  the distance between the old range and the two fresh IDs in branches.
  The private `same_gain` handles the asymmetric case once. In
  `Index.advance_zero` a bare arithmetic pass failed on the logical
  equivalence. Introducing the implication before arithmetic worked.
* `Rows.step` consumes the same old/gaining classification separately
  in upper, attain, go and link. Its local stable and fresh facts
  move the cases to ID equations. `Rows.edge_update` originally looped
  in simplification because an unrestricted split equivalence rewrote
  its own target. Direct rewriting under a dependent decision failed
  too. Specializing to b :: u before simplification worked without
  raising limits. This suggests recording the observation for a
  particular computed argument alongside the mathematical fact.
* `Active` needs private last-init, adjacent duplicate and fresh-last
  list lemmas, an existential label constructor and the actual induction.
  `Rows.path` then converts every member back to a representative
  separately for edges, growth and membership. A reusable relation
  between a collection of IDs and its observations could package
  membership transport. It would still require the class semantics,
  strict shortening and row writes. No change to the frozen library.

No compiler realization is claimed by this layer. The table author
owns the concrete effects, maximality of the observed runs and the
induction assembling Series. A future stronger interface for exact
counter comparison could also maintain surjectivity onto every allocated
row for Bridge.Canonical. Active path reconstruction does not need it.

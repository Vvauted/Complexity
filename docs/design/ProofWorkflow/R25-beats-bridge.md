# R25 Beats bridge

Design in namespace Complexity.Examples.SegmentBeats, module Examples.Language.SegmentBeats.Bridge.
`Stats.push (a : Stats) (c : Nat) : Stats` has total
`a.total - (a.top - c) * a.count`, top `min a.top c`, second and count unchanged.
`Stats.push_of_le (a : Stats) (c : Nat) (h : a.top ≤ c) : a.push c = a`
and `Stats.push_of_lt (a : Stats) (c : Nat) (h : c < a.top) : a.push c = a.lower c`.
Both branches write mx and sm, including equal-value stores. This is a value observation,
never permission to omit effects or charges.

Plan to relate the four columns at index p to stats, retain pre-cap child logical
witnesses, prove admissibility by passing the strict second bound down, then
compose two child runs and the pull. Math owns pointwise summary facts and
visit recurrence. RAM owns heap effects, lowering and costs. Bridge owns
representation preservation and visit matching at the column boundary.

Target API in Complexity.Examples.SegmentBeats (open Complexity.Language
and Complexity.Language.Examples.SegmentBeats).
`Rep t K e p x l h` covers positive keys ≤ K at every layer including hidden stale
children. `Separate t` requires pairwise disjoint views, allowing shared objects.
`Rep.visit` targets any such entry with 0 < p, (p+1)*2^h ≤ B, K*2^h < B, 0 < u.cap.
Output is a Visit at p, l, l+2^h with sum (stats (u.apply x) l h).total,
visits (update x l h u).2, depth ≤ h, new Rep and preservation of Rows
outside the subtree. B is a strict arithmetic bound for the trace. Source and
RAM authors retain argument, capacity and word premises. The preloaded K must
cover stale keys too, even after a decrease. No public library changes.

## First checks

The WSL lock serializes direct Lean invocations. The early Math/Base snapshot
failed at the beta-redex in le_second and sup_eq_max. The early Operations
snapshot hit sup_le_iff, smul_eq_mul and dsimp. Re-synced the math author's
fixes and compiled them locally. No changes to partner files. Machine/Trace
also compiled after creating its scratch output directory.

Storage passed, with one unused simp argument removed. Tree first selected
binary lattice sup_lt_iff/sup_le instead of Finset fold lemmas. Used a
nonempty maximum witness for the two second bounds. Tree now checks,
including Rep.replace, Rep.push and Rep.frame. Bridge's first failure was
rewriting update at variable height. Using update.eq_def at this boundary.
The split proof uses both push heaps even for a value-preserving store.

## Obligation ledger

* Mathematical work includes retaining the old strict second under a legal
  cap, bounding each child second by the old parent second via set inclusion,
  composing repeated minima, admissibility at both pushed children and the
  impossible leaf split. Rep.fork only equates the old and current seconds
  and relates clipped values on the interval. Children may be recursively
  stale. Rep.clean reconstructs a fresh parent from two current children.
* Arithmetic work includes deriving top, total and count bounds once from
  Keys. The product fits by bounding each factor, independent of time.
  K times size is sufficient and can be conservative for uneven inputs.
  Reuse the initial K through calls. Shrinking K to the new maximum can
  invalidate stale witnesses. Child index proofs expand powers of two,
  while the recursive calls require midpoint normalization separately.
* Mechanical work includes six pairwise separations and six successful
  writes derived from reads. After each write the author explicitly
  transports surviving observations across intermediate heaps. For other
  rows this takes 8 read transports in Row.push and 16 in Row.pull.
  Zero difference preserves values by arithmetic but still has both effects.
  The generic need is composition of disjoint cell effects and preservation
  of dependent observations at actual intermediate states.
* Binary ancestry and sibling exclusion are representation work. Applying
  the same exclusion to frame each child through the other, preserving the
  old root until pull and chaining four outside-row facts are bookkeeping.
  OutsideTree concerns complete rows, not all possible external observers.
* The route equality compares the executable numeric dispatch with both
  logical predicates. The author reuses those decisions, the recursion
  witnesses and returned child sums for visit accounting. Reassociation
  of the visit count and normalizing two endpoints remain explicit.
  There is no independent cost induction here. The machine evidence is
  Visit, not a claim based on the final sum.
* The proposed 25/25/20/15/10/5 split (heap, fact reuse, calls, control,
  bounds, diagnostics) is a planning reference. This assignment mainly
  exercises the first two. Source call prices and global amortization
  belong to the other authors. No public tactic or rule was added.

## Integration and checks

Bridge checked after rewriting both the right return index and the Pull
input with the same midpoint equality. Rewriting just the recursive
endpoint also rewrote the interval inside the returned sum and left a
type mismatch at Visit.split. The resulting Rep.visit theorem matches
the signature above. Rep.visit produces an actual Visit without a
post-state or cost premise. The raw trace has the mathematical visit
count and depth at most h. The two pushes are unconditional Lower
witnesses with the exact sm and mx writes.

Representation/Checks initially used the reserved identifier alias.
After renaming, five probes checked. A larger cap cannot overwrite top,
a cap equal to second cannot retain a strict summary, aliased mx and
snd contradict a strict row, a zero cap can split a leaf, and weakening
the strict product bound fails to supply Rep.visit by arithmetic.
Axiom probes for Row.push, Row.pull, Rep.replace, Rep.push, Rep.children,
Rep.join and Rep.visit each reported only propext, Classical.choice and
Quot.sound. Removed raw diagnostics after checking. Scanned partner
declarations for conflicts. No aggregator edits.

## Sequence design

Use the r25-flag Execution and r25-pack Amortized interfaces directly.
Calls records each FunctionArenaExecution and launch at depth h+1 with
each actual heapAccesses member below storage limit h. This address
envelope is limit + (h+2) times the compiled frame size, covering the
preloaded arena and stack. Use out.nextEntry, out.finalPlacement and
out.heap for the tail. Retain the unchanged cursor and final ArenaRep.
Calls indices cons the returned values and add out.result.steps. No
fresh heap or relaunch memory hypothesis at the induction step.

Rep.calls starts from initial Rep, Separate, the index and product
bounds, B fitting the word domain, FunctionCapacity, initial ArenaRep,
positive caps and fitting generated arguments. It derives rootedness
from the four successful root reads. A first attempt to store successive
Env.Rooted.cons facts with inferred types failed because the implicit
variable type was instantiated. Splitting argument positions exposes
the four buffers, with trivial scalar roots. This repeated decomposition
and reconstructing the argument tuple are mechanical. No per-step
representation, potential or price enters the launch assumptions.

Sequence checked in the private WSL scratch with the pinned environment
and shared lock. The stack negative proves that no nonempty Calls exists
when the reservation reaches or exceeds 2^w. Rep.rooted, Rep.calls and
Rep.sequence all reported only propext, Classical.choice and Quot.sound.

## Result and boundary

For n = 2^h, q = us.length and A = us.map Action.chmin, Rep.calls
bounds actual steps by toll * work x 0 h A + q * price 0. Each call
uses Rep.visit followed by Visit.executeAt and price_affine. The fixed
charge includes trampoline initialization, return and halt. The layer
price includes helpers. Rep.sequence applies telescope and visits_log
to that same run. It retains every post-update whole-tree sum, final
Rep on A.foldl Action.next x and the final arena. With Φ and Φ' the
initial and final potentials, both bounds hold together.

* steps + toll * (2 * Φ') ≤ toll * (q * (1 + 8*h) + 2 * Φ) + q * price 0
* steps ≤ toll * (8 * (n + q) * (1 + Nat.log 2 n)) + q * price 0

The executable history covers only range caps. The mixed-action math
theorem is instantiated with caps only. Initial construction, packing,
host request preparation and scheduling are excluded. No exact live
space result or linear heap limit follows from these premises alone.
Further work could construct the preloaded arena and its capacity from
an input layout, and transport a broader external observation through
the same write sequence. Explore reuse of rootedness from read evidence
across independent callers before changing any public rule.

Final physical line counts including headers, comments and blanks are
141 Storage, 154 Tree, 163 Bridge, 48 Checks and 137 Sequence, 643 total.
The two private adapters are away (same-view distinct index, five lines)
and validRead (read to valid extent, four lines). All declaration costs
are included. The five bridge probes and one sequence probe remain.
Only license headers and removal of raw axiom diagnostics differ from
the checked proofs. The coordinator handles aggregate validation.

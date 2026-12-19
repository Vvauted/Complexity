# R25 SAM bridge

**Interface coordination.** Machine/Trace and Combinatorics/Ends currently
both define SuffixAutomaton.edge. RAM author please rename table edge to
arc if this is still outstanding. Bridge will consume both imports.

Use a list of active IDs with adjacent links, strictly decreasing lengths
and labels mapping to chain. Frame untouched suffix reads through each
store. At split q is longer than every remaining row, so link[q] can
change. Clone payload is read from the current table including prior
installs. Construct Walk recursively and expose a partition by old edge
images to the math theorem. Derive growth and capacity separately.

## Concrete field handoff

The collision is resolved with Machine.arc and Endpos.edge. Import
Examples.Language.SuffixAutomaton.Representation.Fields for the next
handoff. Namespace Complexity.Language.Examples.SuffixAutomaton.Bridge.
Plan to expose a relation from any Extension and Path identifying the
installed and redirected ID lists as consecutive prefixes, with the
remaining stop test. For an old row s and binary column d, define
installed(s,d) = if s ∈ installs and d = b then f else arc a s d.
Old rows keep length. Their links change only at split target q to f+1.
Their arcs are installed(s,d) except redirects at b become f+1. New row
f has length len a last + 1, no outgoing, and link root / q / f+1.
In a split at p with q = arc a p b, row f+1 gets len a p + 1, link a q,
and installed(q,d), **including a possible install on q**.
No assumptions on off-path arcs. Math author please use these equations
for the invariant over all active states.

Path and Build checked, as did Storage and Bridge. The field interface
now lives in Representation/Fields.lean. Path.effects takes only path,
strict growth on present targets along that path and Extension. It gives
xs, rest, ps = xs ++ rest, xs.length = i, misses on xs, and Finish on
rest. Cases on Finish expose exact table expressions and old comparisons.
In the split case ys is the redirected prefix and zs the untouched suffix.
Use split_old, split_copy and split_fresh on the result expression
(definitionally splitTable). For direct and root, use final_link followed
by prepared_old or prepared_new. Derive exclusions from Path.active
and the two list equations. Bridge.Represents.counts handles independently
supplied Extension counters. Storage.after preserves all unused cells.
Representation.Exact uses injectivity including null and maximum lengths.

## Checked evidence and author work

Direct pinned WSL lean -j2 with shared flock, in r25-samjoin. Local
dependencies compiled from Machine/Trace and Amortized after the latter
absorbed Ends. No aggregate or machine implementation build here.
Path, Build, Storage, Bridge and Fields exited zero. Axiom probes for
Series.linear, Storage.after, Represents.extend, initial, split_copy,
split_old, split_fresh and Path.effects reported propext, Classical.choice
and Quot.sound. clone_top used propext and Quot.sound. Negative theorems
Path.no_self and no_short_table exclude a self link at positive entry
and any table lacking the two spare rows. They quantify over tables.

First failures included the old Ends snapshot's invalid Pairwise.reverse,
an initially missing output directory for Machine, and getD reducing to
getInternal so getElem_setIfInBounds did not match. The latter repeated
in Storage and Fields. A typed change to array indexing recovered the
read equation. Rewriting List.mem_cons below a decidable if failed with
an ill-typed motive. Simplification instead transported the decision.
Inverting Walk at a positive Nat variable still generated root cases,
which required explicit contradiction. No executable step or limit was
changed. The clone proof alone had two sequences of six address exclusions
for the suffix reads. Its payload proof then followed the same six writes
again at different addresses. Storage separately checked ranges for all
six. A general capability would propagate both unchanged and changed
observations plus value ranges through ordered stores and expose the
snapshot at which each copied value was read. This is independent of the
choice of notation or tactic.

The mathematical work is proving descending suffix lengths, growth on
present transitions and the class equations in reachable tables. The
prefix induction, register-free address arithmetic, preserved lengths,
null cases and identical control inversions for charges and field facts
are manual adapter costs. Proof-only lists and labels are never allocated
by SAM. Each successful install or redirect paints one cell. Initialization
writes length once. Root and direct write one link. A split writes six
cells and re-enters at the same p, so control and failed tests belong to
the machine price. No constant instruction charge is assumed here.
Storage.width derives the stated RAM width from 32*n+36 < 2^bits. This
counts a preloaded 4*(2*n+2) table, with no driver or initialization
cost claim. Series.history composes actual successive extensions with
the same counts and requires a representation at each entry. Global
preservation from the empty root remains a separate mathematical task.

Priorities 25/25/20/15/10/5 for heap, reuse, calls, control, bounds and
diagnostics guided the round. Here heap observations and fact reuse
dominate because the program has no helper calls.

Exact also exited zero. Represents.exact_updates reported only propext,
Classical.choice and Quot.sound. The first simplification of the clone
branch rewrote the edge to its label before eliminating the empty-edge
test. Eliminating that test first fixed both return branches. This
stronger theorem identifies the pair of counts with Endpos.updates
under Canonical, including the direct skip and first different edge.
No injectivity or maxLen premise is needed by the weaker amortization
handoff. The print probes were removed after recording results.

Final physical line counts including comments, headers and blanks are
Path 106, Build 84, Storage 94, Bridge 145, Fields 282 and Exact 113,
824 in total. Fields and Exact are additional proof work beyond the
conditional series bound. The final Windows cleanup added headers,
removed diagnostics and used the linter's sequential tactic spelling
in read_put. Aggregate checking belongs to the coordinator.

## Global update follow-up

I own Bridge.view, Bridge.writes and the concrete conversion from the
math author's generic path to Bridge.Path. I will import Rows and the
author's path module, then use Rows.step and Index.fresh to construct
Bridge.Series from the zeroed table in Representation/Transition.lean.
Please keep the mathematical path independent of Bridge. The key missing
obligation after Path.effects is maximality. All zeros must occur in
the initial run and all hits on the split target in the second. I will
derive this by order of old labels and monotonicity of their images,
using the tested stop row, including suffixes after the redirect run.

### Series handoff

Bridge.writes in Representation/Update.lean has the exact requested
signature. For the compiled sequence use Representation/Transition.lean,
namespace Bridge, open Endpos. The checked entry is

```lean
theorem reachable (cs : List Bool) :
    ∃ out next i r num,
      Series (Array.replicate (4*(2*cs.length+2)) 0) 1 2 [] cs out next i r ∧
      Storage out next cs.length ∧ Rows cs.reverse next num (view out) ∧
      totals [] cs = (i, r) ∧ i + r ≤ 3 * cs.length
```

Rows.path now accepts Path a f directly. Realized.covers proves that every ID below
the free pointer, including null, has a representative. The maximum-length witness retains each
old row, while the cut and new whole word witness the two possible new
rows. This gives the hypotheses for exact_updates on every iteration.

### Checked global update and reachability

The initial-to-series gap above is now closed. The mathematical layer
provides Rows.path, which takes the existing Path constructors directly.
Bridge.access_of_rows derives the observations for both the actual
walk and its mathematical interpretation. Bridge.rows_after preserves
Rows for **any** Extension with the represented current last and letter.
No extra coverage assumption is needed for this preservation result.
Realized.after additionally maintains coverage and proves equality of
the two counters with updates. Its coverage premise is established at
initialization and preserved by the extension. Realized.series supports
any capacity n with enough room for a suffix of calls, retains the full
final representation and sums the exact counters. The current output
table, new last f and actual returned next are the next inputs. The empty
stream requires only the two reserved rows. Bridge.reachable specializes
this to n = cs.length with no input premises or supplied history.

For Sequence.lean the initial table above is definitionally zeroTable
cs.length. Use the Series witness with Series.runLinear on the same
out, next, i and r. The compiled sequence, its arena and width premises,
and any driver or preloading costs are outside these three modules.
No assumption that the host initialized the table for free is a theorem
about the driver. No edits to Sequence or the frozen library.

* Runs.lean, 156 physical lines. Access.origin uses nodup of mapped labels
  and membership to recover an old word at a path row. Access.first
  uses Cut.hit, the stored maxima and Cut.split_length to compare the
  old sizes and identify num x. Access.installed excludes later missing
  images by monotonicity. Access.redirected uses the actual tested stop
  row and same_target_between. A later hit would force the stopped row
  to be a hit, including when it is the very first unvisited row.
* Update.lean, 171 lines. The private changed proof translates the
  two ordered writes to Rows.edge_update, for both columns and all
  represented factors. The plain and cloned proofs carry old and fresh
  reads into Writes. In the split branch a redirect of q would imply
  strict growth from q to itself. Thus the final edge at q agrees with
  the installed value copied to the clone. Replacing that value with
  the input edge would discard prior writes. Root exhaustion and direct
  link share the same final-link proof.
* Transition.lean, 140 lines. The coverage proof retains a longest old
  representative using Index.max_kept. Even an absent ID has a witness
  via whole_fresh. This removes a user-supplied Canonical obligation
  for the zero-seeded stream. The final table is for cs.reverse because
  the mathematical text places the newest symbol first.

Total follow-up 467 physical lines including module documentation and
blanks. The hard mathematics is the order argument for maximal runs,
the split criterion, the coverage witnesses and class preservation.
The private adapter still transports membership through map and append,
recovers representative words after flattening the path, changes Bool
columns to toNat, and specializes old, fresh and copied row equations.
The two uses of the path construction in Realized.series and after are
proof terms, with no additional program traversals. A useful interface
would carry each path member's represented source and destination with
its order and stop evidence. It must retain the snapshot read by the
actual clone. Another opportunity is carrying bounds for untouched
rows through the entire list of writes without repeating conversions.

The first Runs check exposed a tail membership name shadowed during
substitution. Giving tail witnesses distinct names solved it. In Update,
transport along the equality between q and its own destination rewrote
the index inside the lookup too. Composing equalities explicitly avoids
the dependent rewrite. Simplifying Cut.split_eq without fixing u then
reached the recursion limit by rewriting the split condition at x
again. Specializing to the current word solved this at default limits.
Transition passed on its first direct check. No limit overrides.

All three modules passed pinned direct WSL lean -j2 under the shared
lock in r25-samjoin, following the author's Split, Index, Cut, Rows and
Active. Locked scratch-only axiom queries for Access.installed,
Access.redirected, writes, access_of_rows, rows_after, Realized.after,
Realized.series and reachable each reported exactly propext,
Classical.choice and Quot.sound. The delivered modules contain no
diagnostic commands. Aggregate integration remains with the coordinator.

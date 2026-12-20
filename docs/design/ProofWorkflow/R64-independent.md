# R64 Independent call selection

## Design and scope

Keep the standing 25/25/20/15/10/5 priorities. This probe tests reuse of
the recursive resource hypothesis and the boundary between selecting a
callee and proving its domain. The independent checks cover the existing
trailing prefix and two dependent calls. The coordinator owns any driver
changes. No new command is needed for these clients.

## Recursive prefix

I copied the proof of `WorkDepth.bounds` into an isolated cut, preserving
the statement, induction, read and branch facts, prices and depth. At the
matching cell the original `ram_source_bounds using [ih] simp [core]`
followed by `ram_call_input` suffices. The author supplies the child
hypothesis, the in-bounds read and the comparison. The input solver uses
the actual observation and prefix bound without another projection proof.

For the two nonempty branches I also checked a single shared ending after
`have read := seen.read hi` in the existing combined case block.

```lean
    solve
    | ram_source_bounds simp [core]
    | ram_source_bounds using [ih] simp [core]
      all_goals ram_call_input
```

The stopping branch closes with the first alternative. On the recursive
branch the first alternative leaves goals so Lean tries the second. This
avoids naming an absent hypothesis in the stopping branch. It also tries
the structural proof twice on the recursive path. The existing explicit
case split is already sufficient.

## Selection and negative controls

The competing evidence came from existing theorems at the call site.

```lean
    have wrong := bounds values (target + 1) 0
    simp only [run] at wrong
    have imported := FunctionWorkDepth.renameCalls Wrapper.imports.Trailing.embedding ih
```

* The renamed hypothesis alone failed structurally in the original table.
  With `[imported, ih, wrong]` the step and `ram_call_input` closed.
* With `[wrong, ih]` both numerical comparisons closed. The sole remaining
  input was `target = target + 1 ∧ i.succ - 1 = 0 ∧ xs.Contents heap values ∧ i.succ - 1 ≤ values.size`.
  The first structurally applicable certificate committed the choice.
  Failed domain reasoning did not retry the later correct one.
* Clearing `seen` while keeping the single-cell read prevented full
  closure with `[ih]`. The read does not supply the buffer observation.
* Omitting the list let the tactic return with `StmtCostBound`,
  `StmtDepthBound`, budget, capacity and a natural number still open.
  My initial guard on tactic success therefore failed. The corrected
  guard tries input closure and requires `all_goals done`.

When both certificates are available, the author can select `[ih]`
directly. I also verified ordinary Lean backtracking over complete proofs.

```lean
    solve
    | ram_source_bounds using [wrong] simp [core]
      all_goals ram_call_input
    | ram_source_bounds using [ih] simp [core]
      all_goals ram_call_input
```

This repeats the step and domain solver per candidate and requires all
remaining mathematics to close inside the alternative. For an open
mathematical obligation, keep the desired certificate explicit.

## Dependent calls

In a cut of `WorkDepth.scanBounds` I kept the original reassociation,
introduced the source arguments and unpacked `ready`. I transported
`bounds a k n` and `bounds b k (run a k n)` individually using
`FunctionWorkDepth.renameCalls Wrapper.imports.Trailing.embedding` and
`ram_source_imported%` as `h1` and `h2`. The full
`ram_source_bounds using [h1, h2] simp [countWork]` experiment reached
the default heartbeat limit at `whnf`. I isolated
`ram_source_bounds_step using [h1, h2]` without changing limits.
The following obligations appeared in order.

1. `xs.Contents heap a ∧ n ≤ a.size` follows from the entry domain.
2. `value✝ = n ∧ ys.Contents heap✝ a ∧ value✝ ≤ a.size` uses the first
   domain again on the actual fresh result and intermediate heap.
3. The work comparison charges the first scan twice.
4. Capacity uses `max (run a k n + 1) (max (run a k n + 1) 0)`.

The list is reusable across calls. Even selecting the second certificate
at the second call would require knowing that the result equals
`run a k n` and that the second observation holds on the intermediate
heap. The resource-only continuation has neither fact. The published
`scanBudget` already supplies ordered resource and totality pairs via
one embedding. Its private `countTotal` wraps `count_eval` to expose
both result and heap equality. The caller supplies the second domain
and its fit bound. The existing heap-only control documents why the
result equality matters. No additional adapter or separation premise
was introduced here.

## Validation

Private WSL `Selection.lean` imported the pinned
`Examples.Language.DependentCalls`. Checks used slot 2 under the
exclusive lock with `LEAN_NUM_THREADS=1` and `lean -j2`. The diagnostic
run with goal printing returned a nonzero shell status despite printing
the expected axiom lists. The clean cut with negative guards and no
diagnostic goals exited 0. Each `#print axioms` for the private proofs
`selection`, `choose`, `shared` and the imported `WorkDepth.scanBounds`
and `WorkDepth.scanBudget` reported only `propext`, `Classical.choice`
and `Quot.sound`. The dependent structural probe was deliberately left
open for inspection. No public Lean source changed.

## Second phase with LocalBounds

The published `LocalBounds` API changes the choice for the prefix.
After the same shared read and branch reasoning, both nonempty cases
closed with one line in the private cut.

```lean
    ram_source_bounds +local simp [core]
```

This removed the explicit child selection, the separate input tactic
and the trial of a proof without a call. The induction, prefix fit,
read, branch equation and price hint still come from the author.
No local adapter was needed.

* I kept `ih` before the wrong-key certificate, then tested the reverse
  order by saving a copy after the wrong certificate and clearing the
  earlier `ih`. Both closed with the renamed foreign proof also present.
* With only the foreign proof the step failed. Clearing `seen` with two
  competing domains also failed at selection. With only `ih` and no
  `seen`, the guard required full closure using `all_goals done`.
* For genuine price ambiguity I used `FunctionWorkDepth.mono_bound`
  to increase the child work by one on the same domain, retaining its
  depth. The step itself had to fail with both proofs present. Checking
  failure before demanding closure isolates selection from budget fit.

The checked decimal encoder in `docs/ComplexityDocs/Verification/WorkDepth.lean`
uses the same reversed helper list on both paths. The additional local
contract for one-digit units is proved from the real function. My initial
trial used 15 for the body as the entire function price and left a budget
of 13 for the body. Including the two wrapper instructions gives 17.
The original caller prices and all existing statements are unchanged.
The separate limit checks now also remove the upper bound and test two
overlapping units domains with identical prices. The explicit selection
still succeeds after the ambiguity check. The extra local proofs exercise
competition and are unnecessary for ordinary use.

Both private slot 2 checks exited 0 against the published WSL modules
under the same lock and settings. Each `#print axioms` for `plain`,
`selection`, `reverseOrder`, `packPair` and `checkLimits` reported only
`propext`, `Classical.choice` and `Quot.sound`. Comparing the checked
guide with the Windows file after removing scratch axiom commands showed
only module prose changes. No driver issue surfaced. Selection alone
still cannot supply the postcondition needed in the dependent scan.

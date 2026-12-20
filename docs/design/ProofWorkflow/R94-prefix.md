# R94 — a returned prefix with an unrestricted second array

## Preparation

Use `Wrapper.scan` and `ready` from `Examples/Language/DependentCalls.lean`.
Keep `scanTotal` for the actual return `run b key (run a key len)` and
the original final heap. Only the price proof weakens the first return.
The example's `countTotal` is private. In scratch, the public `count_eval`
and generated `Trailing.count_total_iff` package that single callee.
Applying the iff directly to a raw `FunctionTotal` head failed unification.
Using the generated `Trailing.count_contract` head worked.

Use `FunctionTotal.consequence` with the existing final conjunct of
`ready` in the first precondition. Its post gives `hits ≤ b.size` and
heap equality. No separate caller fit hypothesis is needed. The first
call exposed `value✝ : ℕ` and `observed✝ a✝ : value✝ ≤ b.size` directly.
The old paired driver reached the real second price with `simp [core]`
and reported `the continuation's work cannot be fixed before the call`.
The residual included `run b key value✝ * (callCost Trailing.program
Trailing.countId 0 + 36) + 29 + 2`. Both calls had passed selection.

Induction on the prefix proves `run b key i ≤ i`. Transitivity with
`i ≤ b.size` proves the proposed `runBound b key`. A separate scratch
comparison used `callCost_mono`, multiplication and addition monotonicity,
and `max_le` for depth. Thus the target is
`countWork (run a key len) + countWork b.size + 4 + 2` and
`max (run a key len + 1) (b.size + 1)`. The first scan keeps its actual
matching run. No array exclusion or disjointness is needed.

The slot 1 preparation passed with pinned imports, `LEAN_NUM_THREADS=1`,
`lean -j2` and unchanged limits. Scratch `#print axioms` found no axioms
for `runBound`. The count package, weaker contract, comparison, original
`scanTotal` and exact-bound control used only `propext`, `Classical.choice`
and `Quot.sound`. This control reused `scanBounds` after checking that
the identity-only driver failed. It did not test the planned upper rule.

## Validation with the published driver

[CallEnvelopes.lean](../../ComplexityDocs/Verification/CallEnvelopes.lean)
checks both `function_budget%` and `ram_source_calls +local` with
`via Wrapper.imports.Trailing.embedding simp [core] upper [runBound b key]`.
Both obtain the work and depth above for arbitrary `b`. The first charge
stays exact. The continuation still calls the second count on `hits`,
never on a substitute prefix of length `b.size`. The upper rule uses
the returned inequality, then lifts the bound through the per-match
product, sums, imported call charge and depth maximum. The interactive
proof finishes with addition associativity and reflexive comparisons.

The author still supplies the matching-run induction, the two private
contract steps `count` and `prefixFits`, and the original input facts.
No second proof of the caller's execution or arithmetic transport through
the compiler is needed. The combined theorem reuses `scanTotal` unchanged
for the exact result and heap, independently of the weaker postcondition
used to price the second call.

## Refusals and audit

Separate private runs exposed the following diagnostics without the
failure guards. The chapter retains the missing-rule, strict-premise
and work-only controls immediately before the successful interactive proof.

* Omitting the rule, requiring `i < b.size`, supplying `0 ≤ run b key i`
  or leaving an extra upper limit undetermined all reported
  `the continuation's work cannot be fixed before the call`. The charge
  still contained `run b key value✝ * (callCost Trailing.program Trailing.countId 0 + 36) + 29 + 2`.
  The diagnostic locates the varying expression but does not distinguish
  a missing premise from a rule in the wrong direction.
* Bounding just `core (run b key i)` reported
  `the continuation's depth cannot be fixed before the call` with
  `max (run b key value✝ + 1) 0`.
* Keeping only heap preservation in the first postcondition, even with
  the correct upper rule, failed earlier with
  `no resource domain could be proved for WorkDepth.sourceImportedFunction✝`.
  A price inequality cannot license the second prefix.

The final Windows chapter copied into private WSL scratch passed without
warnings using the pinned imports, slot 1 exclusive lock,
`LEAN_NUM_THREADS=1` and `lean -j2`. Scratch-only `#print axioms` reported
no axioms for `runBound`. Each of `count`, `prefixFits`, `budget`, `scan`
and `WorkDepth.scanTotal` used only `propext`, `Classical.choice` and
`Quot.sound`. No shared build, settings change or program edit was needed.

# R69 independent check on suffix counting and dependent calls

## Design

Use the public `Examples.Language.WorkDepth` suffix counter and the two real invocations in `Examples.Language.DependentCalls`. Test whether the existing structural pass can certify a named layer allowance and whether the caller can share a maximum. Keep the published work and depth as separate checks. All Lean work stayed in isolated WSL scratch with the public module path, slot 2 lock and unchanged settings.

## Recursive proof

The scratch proof uses `run.induct_unfolding values key`, `ram_source_bounds_intro (xs target n)` and the original `input values key len` on arbitrary arrays. After substituting key and length, the author still supplies `hi : i < values.size` from the length premise, simplifies the optional lookup in the branch condition and obtains `seen.read hi` from contents. The recursive hypothesis retains the actual input predicate. Importing `Complexity.Computability.Ram.Compiler.Language.LocalBounds` lets `ram_source_bounds +local simp [core]` select that hypothesis and close each branch. No private call adapter or fresh totality argument was required.

With `h = run values key i`, the work obligations have the following shapes after evaluating primitive, read and return sizes and flattening sums. The entry adds 2 outside this comparison.

- Empty input needs `4 + 4 + 3 ≤ core 0`.
- A miss needs `4 + 8 + 5 + 4 + 4 + 2 + 2 ≤ core 0`. The structural pass already closed this case in the diagnostic run.
- A hit needs `4 + 8 + 5 + 4 + callCost program countId (core h + 2) + 4 + 4 + 3 + 2 ≤ core (h + 1)`. The recursive depth is charged at `h + 1`.

The published `core h = h * (callCost program countId 0 + 36) + 29` supplies both constants. The pass checks them without author arithmetic. It does not infer the tight coefficient.

## Independent allowance

```lean
def emitted := sourceCodeSize (Ram.LocalCompiler.calleeLocals (lowerProgram program)) countBody
def estimate (hits : Nat) := hits * (callCost program countId 0 + emitted) + emitted
```

Using the same induction and observations, `ram_source_bounds +local simp [estimate, emitted, countBody, sourceCodeSize]` certifies work `estimate (run values key len) + 2` and depth `run values key len`. This exposes the additive pieces of the emitted body. It needs no global reduction of the lowered program or the recursive measure. The call charge includes the recursive invocation's work through the induction hypothesis. The separate closed sizes are 105 for the body and 104 for the zero-work call. Static size alone falls short of the public 140 per hit. The new certified estimate allows 209 per hit and 105 at the base. It is a looser alternative for this probe only.

## Dependent caller

Let `x = run a key len` and `y = run b key x`. The second length is the first result. Keep `Wrapper.scan_onArgs (ready a b key len)` and the existing embedded callee prices. After `apply (scanBudget a b key len).property.mono_bound` and introducing the inputs, `ram_bound [scanBudget, countWork]` proves work `countWork x + countWork y + 4 + 2` and `ram_bound [scanBudget]` proves depth `max (x + 1) (y + 1)`.

After `apply (scanBounds a b key len).mono_bound`, plain `ram_bound` proves both comparisons below with opaque call prices.

- `countWork x + countWork y + 4 + 2 ≤ 2 * max (countWork x) (countWork y) + (2 * fieldCount .nat + 2) + 2`
- `max (x + 1) (y + 1) ≤ max x y + 1`

Both prices and the source evidence come from the existing caller certificate. There is no hand projection from the maximum. The second comparison rearranges the same peak. The first gives an upper bound only.

## Controls and boundary

The combined scratch check passed. Inside `fail_if_success`, clearing the induction hypothesis on a hit or clearing the read on a miss prevents the structural proof. The two trailing `done` checks produced unreachable-tactic warnings because the tactics already failed. An earlier attempt to require failure after clearing the read on a hit unexpectedly succeeded. The hit allowance and recursive certificate can cover both paths, so this was a poor test of branch selection. The miss has no recursive certificate. For the wrapper, requiring the inferred work or depth to fit the corresponding published allowance minus one failed independently.

On empty input and a hit, `ram_source_bounds +local simp [estimate]` left arithmetic open and a further `ram_bound [estimate]` failed. Expanding the named size, body and size recursion as above exposed enough fixed overhead. This is the observed obstruction to leaving the size opaque. No new tactic is needed for these consumers. The author still chooses a sufficient price, proves progress and supplies observations for branch selection. This check makes no inference of safety or totality from a size comparison.

In `Combined.lean`, `#print axioms` for `checked`, `bySize`, `pairExact`, `pairEnvelope` and the separate closed numerical comparison `shape` reported only `propext`, `Classical.choice` and `Quot.sound`. Only the closed comparison used `by decide`. No public Lean files changed.

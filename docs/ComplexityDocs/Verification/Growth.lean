/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Analysis.Asymptotics.Growth

/-!
# Comparing growth rates

[Correctness guide](ComplexityDocs/Verification.html) · [Manual](ComplexityDocs.html)

Use `import Complexity.Analysis.Asymptotics.Growth` for `growth_bound` on
mathlib `IsBigO` goals. Both functions take the same input and return reals.
Natural costs can be cast to reals around the whole expression. The tactic
pushes casts through arithmetic on both sides and in the bounds it uses.

## Choosing a different target for each factor

A loop runs up to `n + 1` times. Each iteration costs at most `3 * n + 2`.
There is a fixed setup charge and an alternative branch. Given this numerical
envelope, the following proof bounds it by a quadratic. Each factor is
compared with `n`, while the branch and setup are compared with `n ^ 2`.
-/

namespace ComplexityDocs.Verification.Growth

open Asymptotics Filter

example (setup : ℕ) :
    (fun n : ℕ => ((setup + max (4 * n) ((n + 1) * (3 * n + 2)) : ℕ) : ℝ))
      =O[atTop] (fun n => (n : ℝ) ^ 2) := by
  growth_bound

/-!
Local bounds are available automatically. Use `growth_bound [lemma₁, lemma₂]`
to add instantiated theorems. Here the output size is bounded by a linear
function through an intermediate size. A separate logarithmic estimate
pays for each visit. The linear term also needs the logarithm to absorb one.
-/

example (output size visits : ℕ → ℕ)
    (hout : (fun n => (output n : ℝ)) =O[atTop] (fun n => (size n : ℝ)))
    (hsize : (fun n => (size n : ℝ)) =O[atTop] (fun n => (n : ℝ)))
    (hvisits : (fun n => (visits n : ℝ)) =O[atTop] (fun n => (Nat.log2 n : ℝ)))
    (hone : (fun _ : ℕ => (1 : ℝ)) =O[atTop] (fun n => (Nat.log2 n : ℝ))) :
    (fun n => ((output n * visits n + output n : ℕ) : ℝ))
      =O[atTop] (fun n => (n : ℝ) * Nat.log2 n) := by
  growth_bound

/-!
## What remains to prove

A varying target may approach zero. Even `atTop` says nothing about the
values of an arbitrary function. Here the tactic consumes the bound on
`work` and leaves exactly the comparison for one. The last two lines
justify it with an eventual lower bound.
-/

example (work target : ℕ → ℝ) (hw : work =O[atTop] target)
    (lower : ∀ᶠ n in atTop, 1 ≤ target n) :
    (fun n => work n + 7) =O[atTop] target := by
  fail_if_success (growth_bound; done)
  growth_bound
  change (fun _ : ℕ => (1 : ℝ)) =O[atTop] target
  apply IsBigO.of_norm_eventuallyLE
  simpa only [norm_one] using lower

/-!
The arithmetic rules split sums and maxima on the left. On the right a
summand can dominate only with suitable sign information. For products the
tactic tries matching or swapping factors. For a literal power it estimates
the split from the factors and proves each resulting comparison. It does
not search all polynomial rearrangements or prove logarithmic estimates.

For compiler budgets import
`Complexity.Computability.Ram.Compiler.Language.Program.Asymptotics` and use
`program_time_asymptotics []` or supply additional bounds inside the brackets.
This entry also accounts for `callCost` and `invocationBound`. Unfold the
chosen budget first. The numerical comparison assumes a justified budget.
Execution, capacity and termination require separate proofs.
-/

end ComplexityDocs.Verification.Growth

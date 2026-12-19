/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Language.Syntax
import Complexity.Computability.Ram.Compiler.Language.FunctionBudget

/-!
# Reusing a source proof at the machine boundary

[Verification](ComplexityDocs/Verification.html) ·
[Function depth](ComplexityDocs/Verification/FunctionDepth.html) ·
[Function price](ComplexityDocs/Verification/FunctionPrice.html)

The caller below first applies a lower bound and then an upper bound.
Both helpers are leaves. Each call costs instructions, but the first
helper's frame becomes available before the second call starts.
-/

namespace ComplexityDocs.Verification.FunctionBudget

open Complexity.Language Ram.LanguageCompiler

source_program Clamp where
  def larger (x : Nat) (y : Nat) : Nat := do
    if x < y then
      return y
    else
      return x

  def smaller (x : Nat) (y : Nat) : Nat := do
    if y < x then
      return y
    else
      return x

  def clip (x : Nat) (lo : Nat) (hi : Nat) : Nat := do
    let y ← larger x lo
    let z ← smaller y hi
    return z

private def lower := function_budget% Clamp.program Clamp.largerId
private def upper := function_budget% Clamp.program Clamp.smallerId
private def clip := function_budget% Clamp.program Clamp.clipId using [lower, upper]

example : clip.nesting.val = 1 := rfl

#guard_msgs (drop info) in
#check_failure function_budget% Clamp.program Clamp.clipId using [upper]

/-!
The two projections `.price.property` and `.nesting.property` concern
the lowered body. The public charge `.steps` includes the outer call
and halt. The launch includes the outer frame.

A source proof of `FunctionTotal` supplies a successful execution on
each permitted input. Use it with a represented launch and the actual
input premise. Neither of these follows from the inferred bounds.
-/

variable {w limit : Nat} {placement : Nat → Ram.Word w} {h : Heap}
  {entry : Ram.Source.State w} {x lo hi : Nat}
  {pre : Env Clamp.signatures[Clamp.clipId].params → Heap → Prop}
  {post : Env Clamp.signatures[Clamp.clipId].params → Heap → Nat → Heap → Prop}
  (total : FunctionTotal Clamp.program Clamp.clipId pre post)
  (input : pre (Clamp.clip_args x lo hi) h)

example (launch : FunctionLaunch Clamp.program Clamp.clipId 1 limit placement
    (Clamp.clip_args x lo hi) h entry) :
    ∃ run : FunctionExecution Clamp.program Clamp.clipId limit placement
        (Clamp.clip_args x lo hi) h entry,
      post (Clamp.clip_args x lo hi) h run.value run.heap ∧ run.result.steps ≤ clip.steps :=
  clip.execute launch total input

variable (shallow : FunctionLaunch Clamp.program Clamp.clipId 0 limit placement
  (Clamp.clip_args x lo hi) h entry)

#guard_msgs (drop info) in
#check_failure clip.execute shallow total input

/-!
`execute` tries [ram_source_ranges](ComplexityDocs/Verification/RangeTactic.html)
on the whole program. Pass `(bodies := hRanges)` to reuse an existing
proof and `(capacity := hDepth)` for spare stack capacity. A successful
range check does not supply aliasing, bounds or termination proofs.
Those belong to the source contract.

If the table also contains unrelated functions, `clip.execute_covered`
checks the [entry and its callees](ComplexityDocs/Verification/CallCoverage.html).
Pass `(cover := h)` to supply an existing closed cover.

See the two-buffer caller in `Examples.Language.OfferCompiled` for an
example with an intervening write. For recursion or input-dependent
costs use the [conditional launch](ComplexityDocs/Verification/RangeLaunch.html).
For bodies outside the checked fragment, supply an explicit feasibility
proof to [execute_le](ComplexityDocs/Verification/FunctionContract.html).
-/

end ComplexityDocs.Verification.FunctionBudget

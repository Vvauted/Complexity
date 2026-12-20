/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Language.Syntax
import Complexity.Computability.Ram.Compiler.Language.FunctionDepth

/-!
# Inferring call depth

[Function costs](ComplexityDocs/Verification/FunctionPrice.html) ·
[Verification](ComplexityDocs/Verification.html)

Import `Complexity.Computability.Ram.Compiler.Language.FunctionDepth` for
`function_depth%`. How many calls can be active inside a function at once?
In `maxThree` the first call returns before the second begins. In `maxFive`
the call to `maxThree` stays active while it calls `larger`.
-/

namespace ComplexityDocs.Verification.FunctionDepth

open Complexity.Language Ram.LanguageCompiler

source_program Peaks where
  def larger (x : Nat) (y : Nat) : Nat := do
    if x < y then
      return y
    else
      return x

  def maxThree (x : Nat) (y : Nat) (z : Nat) : Nat := do
    let pair ← larger x y
    let best ← larger pair z
    return best

  def maxFive (a : Nat) (b : Nat) (c : Nat) (d : Nat) (e : Nat) : Nat := do
    let pair ← larger a b
    let triple ← maxThree c d e
    let best ← larger pair triple
    return best

  def scan (xs : Buffer Nat) : Nat := do
    let mut best := 0
    for i in [:xs.length] do
      let x ← xs.get i
      let next ← larger best x
      best := next
    return best

private def leaf := function_depth% Peaks.program Peaks.largerId
private def three := function_depth% Peaks.program Peaks.maxThreeId using leaf.property
private def five := function_depth% Peaks.program Peaks.maxFiveId using
  [leaf.property, three.property]

example : leaf.val = 0 := rfl
example : three.val = 1 := rfl
example : five.val = 2 := rfl

/-!
`FunctionDepth program fn` pairs a sufficient internal depth `.val` with
its proof `.property`. Each call needs its callee's depth plus one. Use
the maximum across sequential calls. The runner adds its own outer frame.
The [instruction bound](ComplexityDocs/Verification/FunctionPrice.html)
still charges every executed call.
-/

example : FunctionDepthBound Peaks.program Peaks.maxFiveId
    (fun _ _ => True) (fun _ _ => 2) :=
  five.property

/-- Both calls can reuse the same capacity for any certified helper bound. -/
example (helper : FunctionDepth Peaks.program Peaks.largerId) :
    (function_depth% Peaks.program Peaks.maxThreeId using helper.property).val =
      helper.val + 1 := by
  change max (helper.val + 1) (max (helper.val + 1) 0) = helper.val + 1
  simp

/-!
In `scan`, each iteration finishes its call to `larger` before the next
test. The same frame suffices for any number of iterations.
-/

example : (function_depth% Peaks.program Peaks.scanId using leaf.property).val = 1 := rfl

/-!
`function_depth%` takes the maximum of the guard and body depths. Each
bound must hold at arbitrary entry states, including the state left by
an effectful guard. A body that returns directly skips the next test.
The certificate preserves the same realized return at the inferred depth.
Termination, instruction bounds and safety still require separate proofs.

Every call needs a matching proof. Its precondition must hold at the call
site, and the inferred depth must be independent of the caller's inputs.
For conditional bounds, use `ram_source_depth_intro` and
`ram_source_depth_step` to inspect remaining goals. The latter stops at
loops by default. Use `ram_source_depth_step +loops` to try the uniform
rule interactively.
-/

#guard_msgs (drop info) in
#check_failure function_depth% Peaks.program Peaks.maxThreeId

#guard_msgs (drop info) in
#check_failure function_depth% Peaks.program Peaks.maxThreeId using three.property

variable (restricted : FunctionDepthBound Peaks.program Peaks.largerId
  (fun args _ => 0 < args.head) (fun _ _ => 0))

#guard_msgs (drop info) in
#check_failure function_depth% Peaks.program Peaks.maxThreeId using restricted

variable (varying : FunctionDepthBound Peaks.program Peaks.largerId
  (fun _ _ => True) (fun args _ => args.head))

#guard_msgs (drop info) in
#check_failure function_depth% Peaks.program Peaks.maxThreeId using varying

#guard_msgs (drop info) in
#check_failure function_depth% Peaks.program Peaks.scanId

#guard_msgs (drop info) in
#check_failure function_depth% Peaks.program Peaks.scanId using restricted

#guard_msgs (drop info) in
#check_failure function_depth% Peaks.program Peaks.scanId using three.property

end ComplexityDocs.Verification.FunctionDepth

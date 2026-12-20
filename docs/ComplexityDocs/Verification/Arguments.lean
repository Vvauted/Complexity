/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Language.Syntax
import Complexity.Computability.Ram.Compiler.Language.ArgumentTactic
import Complexity.Computability.Ram.Compiler.Language.FunctionExecution
import Complexity.Computability.Ram.Compiler.Language.LaunchTactic

/-!
# Checking the word ranges of function arguments

[Verification](ComplexityDocs/Verification.html) ·
[Function budgets](ComplexityDocs/Verification/FunctionBudget.html) ·
[Repeated calls](ComplexityDocs/Verification/CallSeries.html)

Import `Complexity.Computability.Ram.Compiler.Language.ArgumentTactic` to
build or reuse the `arguments` field of a launch. In this example the caller
passes two views and an index. The helper receives one view and two numbers.
To construct a range proof, use a generated `_args` tuple or a visible
chain of `Env.cons` bindings. To consume one, the parameter types also
suffice. An abstract environment yields ranges for its own projections.
-/

namespace ComplexityDocs.Verification.Arguments

open Complexity.Language Ram.LanguageCompiler

source_program Transfer where
  def put (dst : Buffer Nat) (slot : Nat) (value : Nat) : Unit := do
    dst.set slot value
    return

  def copyAt (src : Buffer Nat) (slot : Nat) (dst : Buffer Nat) : Unit := do
    let value ← src.get slot
    put dst slot value
    return

variable {w limit : Nat} {placement : Nat → Ram.Word w} {heap : Heap}
  {entry : Ram.Source.State w} {xs ys : Buffer .nat} {i v : Nat}

/-!
## Build a launch

`ram_arguments` splits the tuple into word bounds. A legal index fits
by transitivity with the source length bound. The two views may alias.
Successful reads and writes still need the corresponding heap facts and
index bounds for each view.
-/

example (capacity : FunctionCapacity Transfer.program Transfer.copyAtId w 1 limit)
    (memory : HeapRep placement limit heap entry) (inside : i < xs.length)
    (left : xs.length < 2 ^ w) (right : ys.length < 2 ^ w) :
    FunctionLaunch Transfer.program Transfer.copyAtId 1 limit placement
      (Transfer.copyAt_args xs i ys) heap entry := by
  refine ⟨capacity, ?_, memory⟩
  ram_arguments

/-!
Each missing bound becomes a separate goal. Here the author selects
the current value from a family of bounds.
-/

example (incoming : Nat → Nat) (j count : Nat) (hj : j < count)
    (fits : ∀ k, k < count → incoming k < 2 ^ w)
    (inside : i < ys.length) (len : ys.length < 2 ^ w) :
    EnvFits w (Transfer.put_args ys i (incoming j)) := by
  fail_if_success solve | clear fits; ram_arguments
  ram_arguments
  exact fits j hj

/-!
## Reuse a represented view

Import `Complexity.Computability.Ram.Compiler.Language.LaunchTactic` for
`ram_launch capacity, memory`. It uses local `Valid` or `Contents` evidence
on the represented heap to bound the view length. Here a legal slot then
fits, but the incoming value is unrelated to the view. Supply its bound
with `using`. Omit that clause when the needed facts are already local.

A successful read on this heap also supplies the view length, a legal
index and a word bound for the value read. For two consecutive reads
`h.read xs i = .ok j` and `h.read xs j = .ok k`, the tactic can prepare
`xs`, `i`, `j` and `k` as arguments without extra projections. Neither
read implies that `k` itself is a legal index. See the
[linked read example](##Examples.Language.LaunchReads).

A launch checks that arguments fit. The source proof of a successful
write still needs a valid destination and an in-bounds slot.
-/

example (capacity : FunctionCapacity Transfer.program Transfer.putId w 0 limit)
    (memory : HeapRep placement limit heap entry) (valid : ys.Valid heap)
    (inside : i < ys.length) (incoming : Nat → Nat) (j count : Nat) (hj : j < count)
    (fits : ∀ k, k < count → incoming k < 2 ^ w) :
    FunctionLaunch Transfer.program Transfer.putId 0 limit placement
      (Transfer.put_args ys i (incoming j)) heap entry := by
  ram_launch capacity, memory using [fits j hj]

/-!
## Recover individual bounds

Pass `launch.arguments` to request the bounds in the order the next proof
needs them. The tactic also combines them with local arithmetic facts.
-/

example (launch : FunctionLaunch Transfer.program Transfer.copyAtId 1 limit placement
    (Transfer.copyAt_args xs i ys) heap entry) (j : Nat) (before : j < i) :
    xs.length < 2 ^ w ∧ ys.length < 2 ^ w ∧ j < 2 ^ w := by
  have lengthFits : xs.length < 2 ^ w := by ram_arguments using launch.arguments
  refine ⟨lengthFits, ?_⟩
  ram_arguments using launch.arguments

/-!
The `ready` premise of `FunctionLaunch.execute_le` supplies a local
`EnvFits` proof. Use it directly. Here the current source precondition
also implies that the next index fits when the length fits.
-/

example : EnvFits w (Transfer.put_args ys i v) → v < 2 ^ w := by
  intro ranges
  ram_arguments using ranges

example : i < ys.length →
    EnvFits (Γ := Transfer.signatures[Transfer.putId].params) w (Transfer.put_args ys i v) →
    v < 2 ^ w ∧ i + 1 < 2 ^ w ∧ ys.length < 2 ^ w := by
  intro current ranges
  ram_arguments using ranges

/-!
Generated `_onArgs` predicates project the arguments from the tuple.
The same ranges apply to these projections. The caller's separate proof
of both views' validity remains available for the last goal.
-/

example (current : xs.Valid heap ∧ ys.Valid heap)
    (ranges : EnvFits w (Transfer.copyAt_args xs i ys)) :
    Transfer.copyAt_onArgs (fun src slot dst =>
      dst.length < 2 ^ w ∧ src.length < 2 ^ w ∧ slot < 2 ^ w ∧ dst.Valid heap)
      (Transfer.copyAt_args xs i ys) := by
  ram_arguments using ranges
  exact current.2

/-!
Fitting the helper's original value cannot justify a different value.
In particular the first number outside the word range is rejected.
-/

example (launch : FunctionLaunch Transfer.program Transfer.putId 0 limit placement
    (Transfer.put_args ys i v) heap entry) :
    v < 2 ^ w ∧ ¬ EnvFits w (Transfer.put_args ys i (2 ^ w)) := by
  constructor
  · ram_arguments using launch.arguments
  intro bad
  have impossible : 2 ^ w < 2 ^ w := by
    fail_if_success solve | clear bad; ram_arguments using launch.arguments
    ram_arguments using bad
  exact Nat.lt_irrefl _ impossible

/-!
## Parameters behind a cast

At a registered entry point, `ram_arguments using p.args_fit admitted`
makes the initial parameter ranges available before the first call.
The tactic projects a known signature even when the environment is
abstract. It cannot justify a separate scalar without a link to the
arguments. For a two-call example see `Examples.Language.StagedResources`.
-/

example (args : Env [.nat, .nat]) (initial : EnvFits w args) :
    args.tail.head < 2 ^ w ∧ args.head < 2 ^ w := by
  ram_arguments using initial

example (args : Env [.nat, .nat]) (initial : EnvFits w args) (extra : Nat)
    (fits : extra < 2 ^ w) : extra < 2 ^ w ∧ args.head < 2 ^ w := by
  fail_if_success solve | clear fits; ram_arguments using initial
  ram_arguments using initial

end ComplexityDocs.Verification.Arguments

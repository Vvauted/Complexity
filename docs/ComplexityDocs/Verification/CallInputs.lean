/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Language.Syntax
import Complexity.Computability.Ram.Compiler.Language.CallInputs

/-!
# Checking a callee's input

A caller advances the shorter of two prefixes by one. The helper computes
the remaining gap. Its domain excludes truncated subtraction and requires
both prefixes to fit in the original input. Use `ram_call_input` on one
instantiated precondition. Here it projects the generated arguments and
uses the caller's strict inequality. The sibling goal stays open.

For consecutive calls in a realization or work proof, use
`ram_source_calls using [(costFirst, specFirst), (costSecond, specSecond)]`.
The pairs follow execution order. The second call starts on the heap
returned by the first. Any unproved input remains a goal at its call site.
-/

namespace ComplexityDocs.Verification.CallInputs

open Complexity.Language Ram.LanguageCompiler

source_program Prefix where
  def gap (short : Nat) (long : Nat) : Nat := do
    return long - short

private def ordered (size short long : Nat) : Prop :=
  short ≤ long ∧ long ≤ size

variable {i j n : Nat}

example (bounds : i + 1 < j ∧ j ≤ n) :
    Prefix.gap_onArgs (ordered n) (Prefix.gap_args (i + 1) j) ∧ i < n := by
  constructor
  fail_if_success
    have : Prefix.gap_onArgs (ordered n) (Prefix.gap_args j (i + 1)) := by
      ram_call_input
  ram_call_input
  exact lt_of_lt_of_le (by omega : i < j) bounds.2

/-!
If the size bound is missing, the whole input remains. Supply the missing
fact before retrying, or prove the original predicate directly.
-/

example (step : i < j) (limit : j ≤ n) :
    Prefix.gap_onArgs (ordered n) (Prefix.gap_args (i + 1) j) := by
  fail_if_success
    clear limit
    ram_call_input
  exact ⟨Nat.succ_le_of_lt step, limit⟩

/-!
## Check observations at the call site

Two reads at definitionally equal indices give the same value on the same
heap. To carry contents through a store, supply separation as well.
-/

variable {before after : Heap} {src dst : Buffer .nat} {xs : Array Nat} {x y : Nat}

example (loaded : after.read src i = .ok x)
    (known : after.read src (i + 0) = .ok y) : x = y := by
  ram_call_input

example (loaded : after.read src i = .ok x) (old : before.read src i = .ok y)
    (same : before = after) : x = y := by
  fail_if_success
    clear same
    ram_call_input
  subst before
  ram_call_input

example (seen : src.Contents before xs) (write : before.write dst i x = .ok after)
    (apart : src.Disjoint dst) : src.Contents after xs := by
  fail_if_success
    clear apart
    ram_call_input
  ram_call_input

end ComplexityDocs.Verification.CallInputs

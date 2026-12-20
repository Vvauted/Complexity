/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import ComplexityDocs.Verification.FunctionPrice
import Complexity.Computability.Ram.Compiler.Language.Arena.Measured.MeasureTactic

/-!
# Measure a cache hit and a cache miss

[Function prices](ComplexityDocs/Verification/FunctionPrice.html) ·
[Measured stores](ComplexityDocs/Verification/MeasuredStores.html)

`Cache.fill` reads a cell and tests whether it is zero. A miss stores
and returns the fallback. A hit returns the old value without writing.
`arena_measure` uses the read to justify the branch before comparing
the resulting charge with any stated allowance.
-/

namespace ComplexityDocs.Verification.ObservedBranches

open Complexity.Language Ram.LanguageCompiler
open ComplexityDocs.Verification.FunctionPrice

private abbrev Fill (w limit cursor : Nat) (xs : Buffer .nat) (i fallback : Nat)
    (h : Heap) (price : Nat) :=
  ArenaReturns Cache.program w limit 0 Cache.fillBody
    ⟨Cache.fill_args xs i fallback, h⟩ cursor cursor price

/-!
## Infer the body charges

Leave the price open with `⟨_, by …⟩` before introducing any inputs.
On a miss, `using [effects]` exposes the read and write equations at
one entry heap. The write supplies the successor heap. Both the store
and the return require a proof that the fallback fits.
-/

private def miss : { price : Nat // ∀ {w limit cursor i fallback : Nat}
    {xs : Buffer .nat} {h finish : Heap},
    xs.length < 2 ^ w → fallback < 2 ^ w →
    (h.read xs i = .ok 0 ∧ h.write xs i fallback = .ok finish) →
    Fill w limit cursor xs i fallback h price } := ⟨_, by
  intro w limit cursor i fallback xs h finish fits small effects
  fail_if_success solve
    | clear small
      arena_measure using [effects]
  arena_measure using [effects]⟩

/-!
On a hit, the nonzero read rules out the store. The old value must
fit the word. A physical launch also checks the fallback argument,
even when the body skips it.
-/

private def hit : { price : Nat // ∀ {w limit cursor i fallback old : Nat}
    {xs : Buffer .nat} {h : Heap},
    xs.length < 2 ^ w → old < 2 ^ w → h.read xs i = .ok old → old ≠ 0 →
    Fill w limit cursor xs i fallback h price } := ⟨_, by
  intro w limit cursor i fallback old xs h fits small loaded present
  arena_measure⟩

/-!
Both paths pay for the read and comparison. The true branch pays three
instructions for control flow and the false branch pays two. A miss
also pays for the write and its sequencing jump.

The function price covers both paths and adds two instructions for
return-flag initialization. An external invocation also pays for the
call and halt. To conclude a machine execution, supply the physical
launch and a source totality proof.
-/

example : hit.val = 15 := rfl
example : miss.val = hit.val + (writeCodeSize + 2) + 1 := rfl
example : miss.val = 23 := rfl
example : (function_cost% Cache.program Cache.fillId).val = miss.val + 2 := rfl

/-!
## When the test is unknown

For an arbitrary `old`, the store equation shows that the write can
succeed if needed. It does not imply that the program took that branch.
The driver checks both paths and compares their maximum with 23.
-/

variable {w limit cursor i fallback old : Nat} {xs : Buffer .nat} {h finish : Heap}

private theorem eitherPath (fits : xs.length < 2 ^ w) (small : old < 2 ^ w)
    (allowed : fallback < 2 ^ w) (loaded : h.read xs i = .ok old)
    (written : h.write xs i fallback = .ok finish) :
    Fill w limit cursor xs i fallback h 23 := by
  arena_measure

/-!
The following checks reject a hit price for an unknown test, a miss
price one instruction short, and a write on the wrong heap.
-/

variable (fits : xs.length < 2 ^ w) (allowed : fallback < 2 ^ w)

variable (written : h.write xs i fallback = .ok finish)
    (small : old < 2 ^ w) (loaded : h.read xs i = .ok old) in
#guard_msgs (drop info) in
#check_failure (show Fill w limit cursor xs i fallback h 15 from by
  arena_measure)

variable (written : h.write xs i fallback = .ok finish)
    (empty : h.read xs i = .ok 0) in
#guard_msgs (drop info) in
#check_failure (show Fill w limit cursor xs i fallback h 22 from by
  arena_measure)

variable (empty : h.read xs i = .ok 0) (other : Heap)
    (stale : other.write xs i fallback = .ok finish) in
#guard_msgs (drop info) in
#check_failure (show Fill w limit cursor xs i fallback h 23 from by
  arena_measure)

end ComplexityDocs.Verification.ObservedBranches

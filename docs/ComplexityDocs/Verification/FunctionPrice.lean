/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Language.Syntax
import Complexity.Computability.Ram.Compiler.Language.FunctionPrice

/-!
# Inferring a function cost across calls

[Compilation](ComplexityDocs/Verification/Compilation.html) ·
[Verification](ComplexityDocs/Verification.html)

Import `Complexity.Computability.Ram.Compiler.Language.FunctionPrice` for
`function_cost%`. Here zero marks an empty cell. The first call supplies
the fallback for the second call on the same buffer. The indices may coincide.
-/

namespace ComplexityDocs.Verification.FunctionPrice

open Complexity.Language Ram.LanguageCompiler

source_program Cache where
  def fill (xs : Buffer Nat) (i : Nat) (fallback : Nat) : Nat := do
    let old ← xs.get i
    if old == 0 then
      xs.set i fallback
      return fallback
    else
      return old

  def pair (xs : Buffer Nat) (i : Nat) (j : Nat) (fallback : Nat) : Nat := do
    let first ← fill xs i fallback
    let second ← fill xs j first
    return second

  def count (n : Nat) : Nat := do
    let mut i := 0
    while i < n do
      i := i + 1
    return i

private def fillCost := function_cost% Cache.program Cache.fillId
private def pairCost := function_cost% Cache.program Cache.pairId using fillCost.property

/-!
`FunctionPrice program fn` pairs the inferred upper bound `.val` with
its proof `.property`. When the read value is unknown, the branch rule
takes the larger path charge. Each call uses the same certificate at its
actual arguments and heap.
-/

example : FunctionCostBound Cache.program Cache.pairId
    (fun _ _ => True) (fun _ _ => pairCost.val) :=
  pairCost.property

/-- For any certified helper price, the caller pays for both calls,
its scalar return and its initialization. -/
example (helper : FunctionPrice Cache.program Cache.fillId) :
    (function_cost% Cache.program Cache.pairId using helper.property).val =
    let charge := callCost Cache.program Cache.fillId helper.val
    charge + (charge + 4) + 2 := by
  rfl

/-!
The proof covers realized returns on the fixed heap. Establish successful
accesses, termination and machine readiness separately. A complete run
also pays for the outer call and halt.

Calls require a matching cost proof. A proof for the caller cannot stand
in for its helper. If a helper's bound requires a valid index, the pass
must establish that premise at each call. A loop needs a separate argument
about the number and cost of its iterations. Use `ram_source_cost` directly
to work on remaining obligations.
-/

#guard_msgs (drop info) in
#check_failure function_cost% Cache.program Cache.pairId

#guard_msgs (drop info) in
#check_failure function_cost% Cache.program Cache.pairId using pairCost.property

variable (restricted : FunctionCostBound Cache.program Cache.fillId
  (fun args _ => args.tail.head < args.head.length) (fun _ _ => fillCost.val))

#guard_msgs (drop info) in
#check_failure function_cost% Cache.program Cache.pairId using restricted

#guard_msgs (drop info) in
#check_failure function_cost% Cache.program Cache.countId

end ComplexityDocs.Verification.FunctionPrice

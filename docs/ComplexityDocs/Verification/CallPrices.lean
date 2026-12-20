/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Examples.Language.FramedCalls
import Examples.Language.TraversalDepth
import Complexity.Language.Verification.Path
import Complexity.Computability.Ram.Compiler.Language.LocalCalls

/-!
# A uniform price for two updates with an unknown first cap

The first call supplies a cap. Its contract tells us only that the cap
exceeds the input and that the heap is unchanged. The second traversal
needs the exact contents left by the first one. Its price needs only
their size. Use `simp [Array.size_map]` on the chain to prove the size
identity while the returned cap is still in scope.
-/

namespace Complexity.Language.Examples.Traversal

open Ram.LanguageCompiler
open Alternating (updated)

source_program Reapply importing Implementation where
  def adjust (xs : Buffer Nat) (n : Nat) (q : Nat) : Buffer Nat := do
    let cap ← Implementation.increment n
    Implementation.boundedMap xs cap
    Implementation.boundedMap xs q
    return xs

namespace Reapply

/-- Forget the exact return value while retaining heap preservation. -/
theorem raised :
    FunctionTotal Implementation.program Implementation.incrementId (fun _ _ => True)
      (fun args heap value finish => args.head < value ∧ finish = heap) := by
  apply increment_total.consequence
  · exact fun _ _ h => h
  · rintro args heap value finish _ ⟨rfl, rfl⟩
    exact ⟨Nat.lt_succ_self _, rfl⟩

/-- Reuse the compiled increment bounds on the original domain. -/
theorem incCost :
    FunctionWorkDepth Implementation.program Implementation.incrementId (fun _ _ => True)
      (fun _ _ => 10) (fun _ _ => 0) :=
  FunctionWorkDepth.of_uniform_depth increment_costBound incrementDepth.property

variable (a : Array Nat)

/-- Both updates affect the same view. Their frames compose across the intermediate heap. -/
theorem total : adjust_contract (fun xs _ _ heap => xs.Contents heap a)
    (fun xs n q start out finish =>
      out = xs ∧ xs.PreservesOutside start finish ∧
        ∃ cap, n < cap ∧ xs.Contents finish (updated q (updated cap a))) := by
  apply FunctionTotal.of_wp
  intro args heap input
  source_path +local calls [raised, boundedMap_total_frame] via imports.Implementation.embedding
  exact ⟨rfl, by buffer_frame, _, by assumption, by assumption⟩

-- An unrelated identity leaves the returned cap in the second pass's price.
#check_failure (function_budget% program adjustId on
  (adjust_onArgs (fun xs _ _ heap => xs.Contents heap a))
  +local using [raised, incCost, boundedMap_total_frame, boundedMap_workDepth]
  via imports.Implementation.embedding simp [Nat.add_zero])

/-- Price the chain without exposing a cap in the caller's input. -/
noncomputable def inferred :
    FunctionBudgetOn program adjustId (adjust_onArgs (fun xs _ _ heap => xs.Contents heap a)) :=
  function_budget% program adjustId on (adjust_onArgs (fun xs _ _ heap => xs.Contents heap a))
    +local using [raised, incCost, boundedMap_total_frame, boundedMap_workDepth]
    via imports.Implementation.embedding simp [Array.size_map]

/-- Each discarded traversal result incurs a sequence dispatch. -/
def pass (m : Nat) :=
  callCost program (imports.Implementation.map.toFun Implementation.boundedMapId)
    (boundedMapBodyBound m) + 2

/-- Charge the increment, both passes, the buffer return and function initialization. -/
def expected (m : Nat) :=
  callCost program (imports.Implementation.map.toFun Implementation.incrementId) 10 +
    (pass m + (pass m + (2 * fieldCount (.buffer .nat) + 2))) + 2

/-- Both passes reuse the same depth. The inner increment accounts for the second level. -/
theorem prices : ((inferred a).work, (inferred a).depth) = (expected a.size, 2) := rfl

/-- Interactive use leaves the two final comparisons to the caller. -/
theorem bounds : FunctionWorkDepth program adjustId
    (adjust_onArgs (fun xs _ _ heap => xs.Contents heap a))
    (fun _ _ => expected a.size) (fun _ _ => 2) := by
  unfold expected
  ram_source_bounds_intro (xs n q)
  intro heap input
  ram_source_calls +local using [raised, incCost, boundedMap_total_frame, boundedMap_workDepth]
    via imports.Implementation.embedding simp [Array.size_map]
  case budget => exact Nat.le_refl _
  case capacity => exact Nat.le_refl _

end Reapply
end Complexity.Language.Examples.Traversal

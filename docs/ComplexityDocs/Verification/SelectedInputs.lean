/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Examples.Language.Splay.Compiled
import Examples.Language.OfferSeries
import Complexity.Computability.Ram.Compiler.Language.SelectedInputs

/-!
# Selecting nested proof fields at a call

Use `ram_call_input using [packed]` when the needed fact is inside
a selected record or conjunction. The ordinary input solver handles
the argument equalities. Selection looks for a matching proof field
at the requested arguments and heap.
-/

namespace ComplexityDocs.Verification.SelectedInputs

open Complexity.Language Complexity.Language.Examples Ram.LanguageCompiler

section
open Splay BufferTree

/-- The source input includes the represented tree, uniqueness and separation.
The paired bound uses just the represented tree and the two coordinates.
Capacity and range coverage still refer to this launch. -/
theorem launchSplay {w depth limit : Nat} {placement : Nat → Ram.Word w}
    {key : Nat → Nat} {keys left right : Buffer .nat} {tree : Tree Nat}
    {query : Nat} {heap : Heap} {entry : Ram.Source.State w}
    (packed : Implementation.splay_onArgs
      (fun ks ls rs rt q h => rt = root tree ∧ q = query ∧ Input key ks ls rs tree h)
      (Implementation.splay_args keys left right (root tree) query) heap)
    (launch : FunctionLaunch Implementation.program Implementation.splayId depth limit placement
      (Implementation.splay_args keys left right (root tree) query) heap entry)
    (capacity : splayDepthBound tree ≤ depth) :
    ∃ outcome : FunctionExecution Implementation.program Implementation.splayId limit placement
        (Implementation.splay_args keys left right (root tree) query) heap entry,
      Post key keys left right query tree heap outcome.value outcome.heap ∧
      outcome.result.steps ≤ splayInvocationBound key query tree ∧ outcome.Within depth := by
  fail_if_success
    have : Rep key keys right left heap tree := by ram_call_input using [packed]
  fail_if_success
    have : splayCostPre key query tree
        (Implementation.splay_args keys left right (root tree) (query + 1)) heap := by
      ram_call_input using [packed]
  exact (splay_workDepth_at key query tree).execute_covered_within launch
    (splay_total key query tree) packed (by ram_call_input using [packed])
    (.of_all (program_rangePreserving w)) capacity

end

/-- At the next offer to the same index, the new model is given by an
equation. Rewrite it explicitly. The selected postcondition contains
the bound and the cell update containing the new snapshot. -/
theorem nextOffer {xs : Buffer .nat} {i v old steps : Nat} {a next : Array Nat}
    {h finish : Heap} (post : Offer.LowerPost xs i v a h old next finish steps) :
    xs.Contents finish next ∧ i < next.size := by
  -- Selection alone does not rewrite the caller's name for the array.
  fail_if_success have : xs.Contents finish next := by ram_call_input using [post]
  rw [post.next_eq, Array.size_set]
  fail_if_success
    have : xs.Contents h (a.set i (min old v) post.index_lt) := by
      ram_call_input using [post]
  fail_if_success
    have : i + 1 < a.size := by ram_call_input using [post]
  fail_if_success ram_call_input using [post.index_lt]
  ram_call_input using [post]

end ComplexityDocs.Verification.SelectedInputs

/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Examples.Language.Splay.Descent
import Examples.Language.Splay.ResourceBasics
import Complexity.Computability.Ram.Compiler.Language.BoundArithmetic
import Complexity.Computability.Ram.Compiler.Language.CostEquation
import Complexity.Computability.Ram.Compiler.Language.LocalBounds
import Complexity.Language.Tactic.ObservationRules

/-!
# Work and internal depth of the same splay invocation

A single descent identifies the represented grandchild. Work pays for each
rotation, while sequential calls reuse the same depth. Both bounds remain
conditional on successful realization. The single-resource theorems
`splay_costBound_at` and `splay_depthBound_at` use the corresponding projections.
-/

namespace Complexity.Language.Examples.Splay

open Ram.LanguageCompiler

set_option maxHeartbeats 800000 in
/-- Charge by search depth and bound internal calls by half the tree height. -/
theorem splay_workDepth_at (key : Nat → Nat) (query : Nat) (tree : Tree Nat) :
    FunctionWorkDepth Implementation.program Implementation.splayId
      (splayCostPre key query tree)
      (fun _ _ => splayLayerBound * (searchDepth key query tree + 1) + 2) (fun _ _ => splayDepthBound tree) := by
  ram_cost_eq layer := splayLayerBound [rotationCallBound]
  induction tree using splayInduction key query
  case empty =>
    refine ⟨?_, splay_nil_depthBound key query⟩
    apply (splay_nil_costBound key query).mono_bound
    intro args heap input
    simp only [searchDepth_nil, Nat.zero_add, Nat.mul_one]
    omega
  case' leftLeft root other outer child x y inner recursive =>
    have progress : searchDepth key query x + 1 ≤
        searchDepth key query (.node root (.node child x y) other) := by
      cases x <;> simp [searchDepth, outer, inner]
  case' leftRight root other outer child x y inner recursive =>
    have progress : searchDepth key query y + 1 ≤
        searchDepth key query (.node root (.node child x y) other) := by
      cases y <;> simp [searchDepth, outer, inner, Nat.not_lt_of_gt inner]
  case' rightLeft root other outer child x y inner recursive =>
    have progress : searchDepth key query x + 1 ≤
        searchDepth key query (.node root other (.node child x y)) := by
      cases x <;> simp [searchDepth, outer, inner, Nat.not_lt_of_gt outer]
  case' rightRight root other outer child x y inner recursive =>
    have progress : searchDepth key query y + 1 ≤
        searchDepth key query (.node root other (.node child x y)) := by
      cases y <;> simp [searchDepth, outer, inner, Nat.not_lt_of_gt outer, Nat.not_lt_of_gt inner]
  all_goals
    ram_source_bounds_intro (keys left right currentRoot currentQuery)
    intro heap input
    -- Reduce known links while keeping the roots of unknown subtrees intact.
    expose_observations [input] simp [splayCostPre, Implementation.splay_onArgs,
      Env.head_cons, Env.tail_cons, BufferTree.Rep.node_iff,
      BufferTree.root.eq_1, BufferTree.root.eq_2]
    subst currentRoot currentQuery
    ram_source_bounds +local using
      [rotateRightBudget.named rotationBodyBound 0, rotateLeftBudget.named rotationBodyBound 0]
      simp [splayDepthBound, Tree.height]

/-- Recover the instruction work bound from the shared descent. -/
theorem splay_costBound_of_workDepth (key : Nat → Nat) (query : Nat) (tree : Tree Nat) :
    FunctionCostBound Implementation.program Implementation.splayId
      (splayCostPre key query tree)
      (fun _ _ => splayLayerBound * (searchDepth key query tree + 1) + 2) :=
  (splay_workDepth_at key query tree).cost

/-- Recover the internal depth bound from the shared descent. -/
theorem splay_depthBound_of_workDepth (key : Nat → Nat) (query : Nat) (tree : Tree Nat) :
    FunctionDepthBound Implementation.program Implementation.splayId
      (splayCostPre key query tree) (fun _ _ => splayDepthBound tree) :=
  (splay_workDepth_at key query tree).depth

/-- The compiled body pays one layer per search edge and one initial allowance. -/
theorem splay_costBound_at (key : Nat → Nat) (query : Nat) (tree : Tree Nat) :
    FunctionCostBound Implementation.program Implementation.splayId
      (splayCostPre key query tree)
      (fun _ _ => splayLayerBound * (searchDepth key query tree + 1) + 2) :=
  splay_costBound_of_workDepth key query tree

/-- Each recursive step descends two levels. Sequential rotations reuse the frame. -/
theorem splay_depthBound_at (key : Nat → Nat) (query : Nat) (tree : Tree Nat) :
    FunctionDepthBound Implementation.program Implementation.splayId
      (splayCostPre key query tree) (fun _ _ => splayDepthBound tree) :=
  splay_depthBound_of_workDepth key query tree

end Complexity.Language.Examples.Splay

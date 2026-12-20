/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Examples.Language.Splay.Descent
import Examples.Language.Splay.ResourceBasics
import Complexity.Computability.Ram.Compiler.Language.BoundArithmetic

/-!
# Work and internal depth of the same splay invocation

A single descent identifies the represented grandchild. Work pays for each
rotation, while sequential calls reuse the same depth. Both bounds remain
conditional on successful realization. The single-resource theorems
`splay_costBound_at` and `splay_depthBound_at` use the corresponding projections.
-/

namespace Complexity.Language.Examples.Splay

open Ram.LanguageCompiler

private theorem rightPair :
    FunctionWorkDepth Implementation.program Implementation.rotateRightId
      (fun _ _ => True) (fun _ _ => rotationBodyBound) (fun _ _ => 0) :=
  ⟨rotateRight_costBound, rotateRight_depthBound⟩

private theorem leftPair :
    FunctionWorkDepth Implementation.program Implementation.rotateLeftId
      (fun _ _ => True) (fun _ _ => rotationBodyBound) (fun _ _ => 0) :=
  ⟨rotateLeft_costBound, rotateLeft_depthBound⟩

set_option maxRecDepth 2048 in
private theorem layerRoom :
    2 + callCost Implementation.program Implementation.splayId 0 +
      2 * rotationCallBound + 100 ≤ splayLayerBound := by
  have available : 100 ≤
      sourceCodeSize (Ram.LocalCompiler.calleeLocals (lowerProgram Implementation.program))
        Implementation.splayBody := by decide
  unfold splayLayerBound
  omega

private theorem recursiveRoom {smaller whole : Nat} (progress : smaller + 1 ≤ whole) :
    splayLayerBound * (smaller + 1) + 2 +
        callCost Implementation.program Implementation.splayId 0 +
        2 * rotationCallBound + 100 ≤ splayLayerBound * (whole + 1) := by
  have scaled := Nat.mul_le_mul_left splayLayerBound progress
  have allowance := layerRoom
  simp only [Nat.mul_add, Nat.mul_one] at scaled ⊢
  omega

set_option maxHeartbeats 800000 in
/-- Charge by search depth and bound internal calls by half the tree height. -/
theorem splay_workDepth_at (key : Nat → Nat) (query : Nat) (tree : Tree Nat) :
    FunctionWorkDepth Implementation.program Implementation.splayId
      (splayCostPre key query tree)
      (fun _ _ => splayLayerBound * (searchDepth key query tree + 1) + 2) (fun _ _ => splayDepthBound tree) := by
  have available := layerRoom
  have rightRotation := Nat.le_max_left
    (callCost Implementation.program Implementation.rotateRightId rotationBodyBound)
    (callCost Implementation.program Implementation.rotateLeftId rotationBodyBound)
  have leftRotation := Nat.le_max_right
    (callCost Implementation.program Implementation.rotateRightId rotationBodyBound)
    (callCost Implementation.program Implementation.rotateLeftId rotationBodyBound)
  change _ ≤ rotationCallBound at rightRotation leftRotation
  have initialAllowance (t : Tree Nat) :
      splayLayerBound ≤ splayLayerBound * (searchDepth key query t + 1) := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left splayLayerBound
      (show 1 ≤ searchDepth key query t + 1 by omega)
  induction tree using splayInduction key query
  case empty =>
    refine ⟨?_, splay_nil_depthBound key query⟩
    apply (splay_nil_costBound key query).mono_bound
    intro args heap input
    simp only [searchDepth_nil, Nat.zero_add, Nat.mul_one]
    omega
  all_goals
    ram_source_bounds_intro (keys left right currentRoot currentQuery)
    intro heap input
    simp only [splayCostPre, Implementation.splay_onArgs, Env.head_cons, Env.tail_cons] at input
    rcases input with ⟨rootEq, queryEq, represented⟩
    subst currentRoot currentQuery
    rcases BufferTree.Rep.node_iff.mp represented with
      ⟨nonzero, readKey, readLeft, readRight, repA, repB⟩
    dsimp only [BufferTree.root]
  case hit z a b e =>
    have allowance := initialAllowance (.node z a b)
    ram_source_bounds simp [splayDepthBound, Tree.height]
  case leftEnd z b l =>
    have allowance := initialAllowance (.node z .nil b)
    simp only [BufferTree.root] at readLeft
    ram_source_bounds simp [splayDepthBound, Tree.height]
  case rightEnd z a r =>
    have notLeft := Nat.not_lt_of_gt r
    have allowance := initialAllowance (.node z a .nil)
    simp only [BufferTree.root] at readRight
    ram_source_bounds simp [splayDepthBound, Tree.height]
  case' leftHit | leftLeft | leftRight =>
    rcases BufferTree.Rep.node_iff.mp repA with
      ⟨childNonzero, readChildKey, readChildLeft, readChildRight, repX, repY⟩
    simp only [BufferTree.root] at readLeft
  case' rightHit | rightLeft | rightRight =>
    rcases BufferTree.Rep.node_iff.mp repB with
      ⟨childNonzero, readChildKey, readChildLeft, readChildRight, repX, repY⟩
    simp only [BufferTree.root] at readRight
  case leftHit z b l y x c e =>
    have allowance := initialAllowance (.node z (.node y x c) b)
    ram_source_bounds using [rightPair] simp [splayDepthBound, Tree.height]
  case rightHit z a r y c x e =>
    have notLeft := Nat.not_lt_of_gt r
    have allowance := initialAllowance (.node z a (.node y c x))
    ram_source_bounds using [leftPair] simp [splayDepthBound, Tree.height]
  case' leftLeft root other outer child x y inner recursive =>
    have progress : searchDepth key query x + 1 ≤
        searchDepth key query (.node root (.node child x y) other) := by
      cases x <;> simp [searchDepth, outer, inner]
    have budget := recursiveRoom progress
    ram_source_bounds using [recursive, rightPair] simp [splayDepthBound, Tree.height]
  case' leftRight root other outer child x y inner recursive =>
    have notChildLeft := Nat.not_lt_of_gt inner
    have progress : searchDepth key query y + 1 ≤
        searchDepth key query (.node root (.node child x y) other) := by
      cases y <;> simp [searchDepth, outer, inner, notChildLeft]
    have budget := recursiveRoom progress
    ram_source_bounds using [recursive, rightPair, leftPair] simp [splayDepthBound, Tree.height]
  case' rightLeft root other outer child x y inner recursive =>
    have notChildRight := Nat.not_lt_of_gt inner
    have notLeft := Nat.not_lt_of_gt outer
    have progress : searchDepth key query x + 1 ≤
        searchDepth key query (.node root other (.node child x y)) := by
      cases x <;> simp [searchDepth, outer, inner, notLeft]
    have budget := recursiveRoom progress
    ram_source_bounds using [recursive, rightPair, leftPair] simp [splayDepthBound, Tree.height]
  case' rightRight root other outer child x y inner recursive =>
    have notChildLeft := Nat.not_lt_of_gt inner
    have notLeft := Nat.not_lt_of_gt outer
    have progress : searchDepth key query y + 1 ≤
        searchDepth key query (.node root other (.node child x y)) := by
      cases y <;> simp [searchDepth, outer, inner, notLeft, notChildLeft]
    have budget := recursiveRoom progress
    ram_source_bounds using [recursive, leftPair] simp [splayDepthBound, Tree.height]
  all_goals
    simp_all only [splayCostPre, Implementation.splay_onArgs,
      Env.head_cons, Env.tail_cons, Except.ok.injEq, and_self]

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

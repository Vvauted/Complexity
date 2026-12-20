/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Examples.Language.Splay.Depth
import Complexity.Computability.Ram.Compiler.Language.WorkDepthTactic

/-!
# Work and internal depth of the same splay invocation

A single descent identifies the represented grandchild. Work pays for each
rotation, while sequential calls reuse the same depth. Both bounds remain
conditional on successful realization.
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
  have allTrees : ∀ n (tree : Tree Nat), tree.numNodes = n →
      FunctionWorkDepth Implementation.program Implementation.splayId
        (splayCostPre key query tree)
        (fun _ _ => splayLayerBound * (searchDepth key query tree + 1) + 2) (fun _ _ => splayDepthBound tree) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro tree size
      cases tree with
      | nil =>
        refine ⟨?_, splay_nil_depthBound key query⟩
        apply (splay_nil_costBound key query).mono_bound
        intro args heap input
        have available := layerRoom
        simp only [searchDepth_nil, Nat.zero_add, Nat.mul_one]
        omega
      | node root a b =>
        ram_source_bounds_intro (keys left right currentRoot currentQuery)
        intro heap input
        simp only [splayCostPre, Implementation.splay_onArgs, Env.head_cons, Env.tail_cons] at input
        rcases input with ⟨rootEq, queryEq, represented⟩
        subst currentRoot currentQuery
        rcases BufferTree.Rep.node_iff.mp represented with
          ⟨nonzero, readKey, readLeft, readRight, repA, repB⟩
        have available := layerRoom
        have resultWidth : fieldCount Implementation.signatures[Implementation.splayId].result = 1 := rfl
        have rightRotation := Nat.le_max_left
          (callCost Implementation.program Implementation.rotateRightId rotationBodyBound)
          (callCost Implementation.program Implementation.rotateLeftId rotationBodyBound)
        have leftRotation := Nat.le_max_right
          (callCost Implementation.program Implementation.rotateRightId rotationBodyBound)
          (callCost Implementation.program Implementation.rotateLeftId rotationBodyBound)
        change _ ≤ rotationCallBound at rightRotation leftRotation
        norm_num only [rotationBodyBound, readCodeSize, writeCodeSize] at rightRotation leftRotation
        have initialAllowance : splayLayerBound ≤
            splayLayerBound * (searchDepth key query (.node root a b) + 1) := by
          simpa only [Nat.mul_one] using Nat.mul_le_mul_left splayLayerBound
            (show 1 ≤ searchDepth key query (.node root a b) + 1 by omega)
        dsimp only [BufferTree.root]
        apply Classical.byCases (p := query < key root)
        · intro toLeft
          cases a with
          | nil =>
            simp only [BufferTree.root] at readLeft
            ram_source_bounds_step
            · norm_num only [primCodeSize, readCodeSize, writeCodeSize, fieldCount]
              omega
            · simp only [splayDepthBound, Tree.height]
              omega
          | node child x y =>
            rcases BufferTree.Rep.node_iff.mp repA with
              ⟨childNonzero, readChildKey, readChildLeft, readChildRight, repX, repY⟩
            simp only [BufferTree.root] at readLeft
            apply Classical.byCases (p := query < key child)
            · intro toLeftLeft
              have smaller : x.numNodes < n := by simp only [Tree.numNodes] at size; omega
              have recursive := ih x.numNodes smaller x rfl
              have progress : searchDepth key query x + 1 ≤
                  searchDepth key query (.node root (.node child x y) b) := by
                cases x <;> simp [searchDepth, toLeft, toLeftLeft]
              have budget := recursiveRoom progress
              ram_source_bounds_step using [recursive, rightPair]
              · simp_all only [splayCostPre, Implementation.splay_onArgs,
                  Env.head_cons, Env.tail_cons, Except.ok.injEq, and_self]
              · rw [callCost_eq_add]
                norm_num only [primCodeSize, readCodeSize, writeCodeSize, fieldCount,
                  rotationBodyBound]
                omega
              · simp only [splayDepthBound, Tree.height]
                omega
            · intro toLeftLeft
              apply Classical.byCases (p := key child < query)
              · intro toLeftRight
                have smaller : y.numNodes < n := by simp only [Tree.numNodes] at size; omega
                have recursive := ih y.numNodes smaller y rfl
                have progress : searchDepth key query y + 1 ≤
                    searchDepth key query (.node root (.node child x y) b) := by
                  cases y <;> simp [searchDepth, toLeft, toLeftLeft, toLeftRight]
                have budget := recursiveRoom progress
                ram_source_bounds_step using [recursive, rightPair, leftPair]
                · simp_all only [splayCostPre, Implementation.splay_onArgs,
                    Env.head_cons, Env.tail_cons, Except.ok.injEq, and_self]
                · rw [callCost_eq_add]
                  norm_num only [primCodeSize, readCodeSize, writeCodeSize, fieldCount,
                    rotationBodyBound]
                  omega
                · simp only [splayDepthBound, Tree.height]
                  omega
              · intro toLeftRight
                ram_source_bounds_step using [rightPair]
                · norm_num only [primCodeSize, readCodeSize, writeCodeSize, fieldCount,
                    rotationBodyBound]
                  omega
                · simp only [splayDepthBound, Tree.height]
                  omega
        · intro toLeft
          apply Classical.byCases (p := key root < query)
          · intro toRight
            cases b with
            | nil =>
              simp only [BufferTree.root] at readRight
              ram_source_bounds_step
              · norm_num only [primCodeSize, readCodeSize, writeCodeSize, fieldCount]
                omega
              · simp only [splayDepthBound, Tree.height]
                omega
            | node child x y =>
              rcases BufferTree.Rep.node_iff.mp repB with
                ⟨childNonzero, readChildKey, readChildLeft, readChildRight, repX, repY⟩
              simp only [BufferTree.root] at readRight
              apply Classical.byCases (p := key child < query)
              · intro toRightRight
                have smaller : y.numNodes < n := by simp only [Tree.numNodes] at size; omega
                have recursive := ih y.numNodes smaller y rfl
                have progress : searchDepth key query y + 1 ≤
                    searchDepth key query (.node root a (.node child x y)) := by
                  cases y <;> simp [searchDepth, toLeft, toRight,
                    Nat.not_lt_of_ge (Nat.le_of_lt toRightRight), toRightRight]
                have budget := recursiveRoom progress
                ram_source_bounds_step using [recursive, leftPair]
                · simp_all only [splayCostPre, Implementation.splay_onArgs,
                    Env.head_cons, Env.tail_cons, Except.ok.injEq, and_self]
                · rw [callCost_eq_add]
                  norm_num only [primCodeSize, readCodeSize, writeCodeSize, fieldCount,
                    rotationBodyBound]
                  omega
                · simp only [splayDepthBound, Tree.height]
                  omega
              · intro toRightRight
                apply Classical.byCases (p := query < key child)
                · intro toRightLeft
                  have smaller : x.numNodes < n := by simp only [Tree.numNodes] at size; omega
                  have recursive := ih x.numNodes smaller x rfl
                  have progress : searchDepth key query x + 1 ≤
                      searchDepth key query (.node root a (.node child x y)) := by
                    cases x <;> simp [searchDepth, toLeft, toRight, toRightLeft]
                  have budget := recursiveRoom progress
                  ram_source_bounds_step using [recursive, rightPair, leftPair]
                  · simp_all only [splayCostPre, Implementation.splay_onArgs,
                      Env.head_cons, Env.tail_cons, Except.ok.injEq, and_self]
                  · rw [callCost_eq_add]
                    norm_num only [primCodeSize, readCodeSize, writeCodeSize, fieldCount,
                      rotationBodyBound]
                    omega
                  · simp only [splayDepthBound, Tree.height]
                    omega
                · intro toRightLeft
                  ram_source_bounds_step using [leftPair]
                  · norm_num only [primCodeSize, readCodeSize, writeCodeSize, fieldCount,
                      rotationBodyBound]
                    omega
                  · simp only [splayDepthBound, Tree.height]
                    omega
          · intro toRight
            ram_source_bounds_step
            · norm_num only [primCodeSize, readCodeSize, writeCodeSize, fieldCount]
              omega
            · simp only [splayDepthBound, Tree.height]
              omega
  exact allTrees tree.numNodes tree rfl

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

end Complexity.Language.Examples.Splay

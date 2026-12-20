/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Examples.Language.Splay.Program
import Examples.Language.Splay.Search
import Complexity.Language.Heap.Tree
import Complexity.Computability.Ram.Compiler.Language.CostBound
import Complexity.Computability.Ram.Compiler.Language.Tactic
import Complexity.Computability.Ram.Compiler.Language.FunctionBudget

/-!
# Resource bounds for splay rotations and empty trees

The rotation charges include the generated reads, writes and dispatches.
The search precondition identifies the represented tree at the actual entry heap.
The recursive work and depth proof in `Examples.Language.SplayWorkDepth` uses
these bounds for successful realizations. The outer invocation adds one frame.
-/

namespace Complexity.Language.Examples.Splay

open Ram.LanguageCompiler

/-- Inferred body price and internal nesting for the right rotation. -/
def rotateRightBudget : FunctionBudget Implementation.program Implementation.rotateRightId :=
  function_budget% Implementation.program Implementation.rotateRightId

/-- Inferred body price and internal nesting for the left rotation. -/
def rotateLeftBudget : FunctionBudget Implementation.program Implementation.rotateLeftId :=
  function_budget% Implementation.program Implementation.rotateLeftId

/-- The complete rotation body bound, from two compiled reads, two compiled
writes, two sequence dispatches, a scalar return and flag initialization. -/
def rotationBodyBound : Nat := 2 * readCodeSize + 2 * writeCodeSize + 10

/-- The actual right-rotation function obeys its compiler-derived bound at
every successful represented invocation; no content-dependent bound is needed. -/
theorem rotateRight_costBound :
    FunctionCostBound Implementation.program Implementation.rotateRightId
      (fun _ _ => True) (fun _ _ => rotationBodyBound) :=
  rotateRightBudget.price.property

/-- The independently lowered left rotation has the same body bound. Its
behavioral symmetry is not used as a substitute for instruction accounting. -/
theorem rotateLeft_costBound :
    FunctionCostBound Implementation.program Implementation.rotateLeftId
      (fun _ _ => True) (fun _ _ => rotationBodyBound) :=
  rotateLeftBudget.price.property

/-- Either rotation call pays its actual generated argument/frame/return work
in addition to the verified body bound. -/
def rotationCallBound : Nat :=
  max (callCost Implementation.program Implementation.rotateRightId rotationBodyBound)
    (callCost Implementation.program Implementation.rotateLeftId rotationBodyBound)

/-- The pure mathematical tree determines the initial root and search query;
its representation records the actual values read before the recursive call. -/
def splayCostPre (key : Nat → Nat) (query : Nat) (tree : Tree Nat)
    : Env Implementation.signatures[Implementation.splayId].params → Heap → Prop :=
  Implementation.splay_onArgs fun keys left right currentRoot currentQuery heap =>
    currentRoot = BufferTree.root tree ∧ currentQuery = query ∧
      BufferTree.Rep key keys left right heap tree

/-- A conservative per-level coefficient from this program's actual emitted
code and helper calls. Static code length is used only as a sufficient allowance
for the acyclic non-callee work; recursive execution is charged separately. -/
def splayLayerBound : Nat :=
  sourceCodeSize (Ram.LocalCompiler.calleeLocals (lowerProgram Implementation.program))
      Implementation.splayBody +
    callCost Implementation.program Implementation.splayId 0 + 2 * rotationCallBound + 2

/-- The empty-tree branch incurs only the actual test, branch and return work. -/
theorem splay_nil_costBound (key : Nat → Nat) (query : Nat) :
    FunctionCostBound Implementation.program Implementation.splayId
      (splayCostPre key query .nil) (fun _ _ => 13) := by
  ram_source_cost_intro (keys left right currentRoot currentQuery)
  intro heap input
  simp only [splayCostPre, Implementation.splay_onArgs, Env.head_cons, Env.tail_cons] at input
  rcases input with ⟨rootEq, queryEq, _⟩
  subst currentRoot currentQuery
  dsimp only [BufferTree.root]
  apply StmtCostBound.mono
  · ram_source_cost_step
  · norm_num [primCodeSize]

/-- Internal nesting of the actual splay body. The external trampoline's frame
is accounted for by the shared function invocation interface. -/
def splayDepthBound (tree : Tree Nat) : Nat := tree.height / 2

/-- Rotation helpers do not make calls; their successful reads and writes do
not increase call depth. -/
theorem rotateRight_depthBound :
    FunctionDepthBound Implementation.program Implementation.rotateRightId
      (fun _ _ => True) (fun _ _ => 0) :=
  rotateRightBudget.nesting.property

/-- The other helper likewise needs no nested call frame. -/
theorem rotateLeft_depthBound :
    FunctionDepthBound Implementation.program Implementation.rotateLeftId
      (fun _ _ => True) (fun _ _ => 0) :=
  rotateLeftBudget.nesting.property

/-- An empty input returns without making a call. -/
theorem splay_nil_depthBound (key : Nat → Nat) (query : Nat) :
    FunctionDepthBound Implementation.program Implementation.splayId
      (splayCostPre key query .nil) (fun _ _ => 0) := by
  ram_source_depth_intro (keys left right currentRoot currentQuery)
  intro heap input
  simp only [splayCostPre, Implementation.splay_onArgs, Env.head_cons, Env.tail_cons] at input
  rcases input with ⟨rootEq, queryEq, _⟩
  subst currentRoot currentQuery
  dsimp only [BufferTree.root]
  apply StmtDepthBound.mono
  · ram_source_depth_step
  · simp

/-- The node count gives a shape-independent nesting bound for consecutive
accesses, even when rotations change the height between invocations. -/
theorem splayDepthBound_le_numNodes (tree : Tree Nat) :
    splayDepthBound tree ≤ tree.numNodes / 2 := by
  have heightBound := Tree.height_le_numNodes tree
  unfold splayDepthBound
  omega

end Complexity.Language.Examples.Splay

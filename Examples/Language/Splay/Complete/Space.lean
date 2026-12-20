/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Examples.Language.SplayWorkDepth
import Examples.Language.Splay.Sequence
import Complexity.Computability.Ram.Execution.AddressCover
import Complexity.Computability.Ram.Compiler.Language.FunctionExecution.Space

/-!
# Distinct physical words touched by consecutive splay calls

An arbitrary history records the runner equations but omits the launch depth.
For a touched address, identify the typed invocation at its recorded entry
by the runner equation. Host preparation and query supply are excluded.
-/

namespace Complexity.Language.Examples.Splay.Complete

open BufferTree Ram.LanguageCompiler

variable {w heapLimit : Nat} {placement : Nat → Ram.Word w} {key : Nat → Nat}
  {keys left right : Buffer .nat} {queries : Nat → Nat} {count : Nat}
  {initial : Tree Nat} {heap : Heap} {entry : Ram.Source.State w}
  (history : SplayRunHistory heapLimit placement key keys left right queries count
    initial heap entry)

variable (input : Input key keys left right initial heap)
  (capacity : FunctionCapacity Implementation.program Implementation.splayId w
    (initial.numNodes / 2) heapLimit)
  (keysFit : keys.length < 2 ^ w) (leftFit : left.length < 2 ^ w)
  (rightFit : right.length < 2 ^ w) (queriesFit : ∀ i, i < count → queries i < 2 ^ w)

include input capacity keysFit leftFit rightFit queriesFit

/-- Every touched address lies in the same heap and stack envelope. -/
theorem accesses_below {address : Ram.Word w} (member : address ∈ accesses history) :
    address.toNat < splaySequenceCapacity heapLimit initial.numNodes := by
  obtain ⟨i, hi, touched⟩ := Finset.mem_biUnion.mp member
  have lt := Finset.mem_range.mp hi
  have order := history.inorder i lt.le
  have size : (history.trees i).numNodes = initial.numNodes := by
    rw [← Tree.length_inorder, order, Tree.length_inorder]
  have current : Input key keys left right (history.trees i) (history.heaps i) :=
    ⟨history.represented i lt.le, order.symm ▸ input.unique,
      input.keysLeft, input.keysRight, input.leftRight⟩
  obtain ⟨_, _, _, within⟩ :=
    splay_execute_within current size capacity keysFit leftFit rightFit
      (queriesFit i lt) (history.memory i lt.le)
  exact within.below_of_run (history.run i lt) touched

/-- Distinct physical words across the entire history, independent of request count. -/
theorem accesses_card_le :
    (accesses history).card ≤ splaySequenceCapacity heapLimit initial.numNodes := by
  exact (Finset.card_le_card (Ram.subset_initialSegment_of_lt fun _ member =>
    accesses_below history input capacity keysFit leftFit rightFit queriesFit member)).trans
      (Ram.initialSegment_card_le _ _)

end Complexity.Language.Examples.Splay.Complete

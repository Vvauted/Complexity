/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Examples.Language.SplayWorkDepth
import Examples.Language.Splay.Sequence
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
  obtain ⟨outcome, _, _, within⟩ :=
    splay_execute_within current size capacity keysFit leftFit rightFit
      (queriesFit i lt) (history.memory i lt.le)
  have same : history.steps i = outcome.result.steps :=
    congrArg Ram.RunResult.steps (Option.some.inj ((history.run i lt).symm.trans outcome.run_halted))
  rw [same] at touched
  exact within.heapAccesses_below touched

/-- Distinct physical words across the entire history, independent of request count. -/
theorem accesses_card_le :
    (accesses history).card ≤ splaySequenceCapacity heapLimit initial.numNodes := by
  simpa only [Finset.card_range] using
    (Finset.card_le_card_of_injOn (s := accesses history)
      (t := Finset.range (splaySequenceCapacity heapLimit initial.numNodes)) BitVec.toNat
      (fun _ member => Finset.mem_range.mpr
        (accesses_below history input capacity keysFit leftFit rightFit queriesFit member))
      (fun _ _ _ _ same => BitVec.toNat_inj.mp same))

end Complexity.Language.Examples.Splay.Complete

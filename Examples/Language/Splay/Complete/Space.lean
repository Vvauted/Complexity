/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Examples.Language.SplayWorkDepth
import Examples.Language.Splay.Sequence
import Complexity.Computability.Ram.Compiler.Local.Function.Memory

/-!
# Distinct physical words touched by consecutive splay calls

The history fixes the entry state and elapsed instructions of each invocation.
Recover a measured execution with bounded nesting at that entry, and identify
its duration by the runner equation. All calls share one address interval,
including private stack accesses. Host preparation and query supply are excluded.
-/

namespace Complexity.Language.Examples.Splay.Complete

open BufferTree Ram.LanguageCompiler

private theorem measured_below {signatures : List Signature}
    {program : Complexity.Language.Program signatures} {fn : Fin signatures.length}
    {w depth heapLimit steps bodySteps : Nat} {args value : List (Ram.Word w)}
    {entry finish : Ram.Source.State w} {target : Ram.State w} {address : Ram.Word w}
    (cap : FunctionCapacity program fn w depth heapLimit)
    (measured : Ram.Source.FunctionMeasuredExec (programControl program) (lowerProgram program)
      heapLimit depth (lowerFunc program fn) args bodySteps entry value finish)
    (recorded : Ram.LocalCompiler.Function.runUntil (programControl program) (lowerProgram program)
      fn.val (contextSize signatures[fn].params) heapLimit args entry =
        some ⟨target, steps, .halted⟩)
    (member : address ∈ Ram.heapAccesses (lowerCode program fn) steps
      (Ram.LocalCompiler.Function.start (programControl program) heapLimit args entry)) :
    address.toNat < heapLimit + (depth + 1) * Ram.ABI.frameSize (programControl program) := by
  have compiled := compile_eq_some program fn
  have lookup := lowerProgram_lookup program fn
  obtain ⟨_, run, _, _⟩ := Ram.LocalCompiler.Function.runUntil_eq_of_measured
    (f := lowerFunc program fn) compiled lookup cap.codeCapacity cap.stackCapacity measured
  have same := congrArg Ram.RunResult.steps (Option.some.inj (recorded.symm.trans run))
  change steps = Ram.LocalCompiler.Function.callSteps
    (programControl program) (lowerFunc program fn) bodySteps + 1 at same
  rw [same] at member
  exact Ram.LocalCompiler.Function.heapAccesses_below (f := lowerFunc program fn)
    compiled lookup cap.codeCapacity cap.stackCapacity measured member

variable {w heapLimit : Nat} {placement : Nat → Ram.Word w} {key : Nat → Nat}
  {keys left right : Buffer .nat} {queries : Nat → Nat} {count : Nat}
  {initial : Tree Nat} {heap : Heap} {entry : Ram.Source.State w}
  (history : SplayRunHistory heapLimit placement key keys left right queries count
    initial heap entry)

/-- Union of actual reads and writes, counting reused addresses only once. -/
def accesses : Finset (Ram.Word w) :=
  (Finset.range count).biUnion fun i =>
    Ram.heapAccesses (lowerCode Implementation.program Implementation.splayId) (history.steps i)
      (Ram.LocalCompiler.Function.start (programControl Implementation.program) heapLimit
        (envWords placement
          (Implementation.splay_args keys left right (root (history.trees i)) (queries i)))
        (history.entries i))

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
  have memory := history.memory i lt.le
  have fits : EnvFits w
      (Implementation.splay_args keys left right (root (history.trees i)) (queries i)) :=
    splay_args_fits current.represented keysFit leftFit rightFit (queriesFit i lt)
  have spec := splay_total key (queries i) (history.trees i)
  have real := FunctionRealizable.of_rangePreserving_depth (depth := initial.numNodes / 2)
    capacity.positive (program_rangePreserving w) spec
    (splay_workDepth_at key (queries i) (history.trees i)).depth
    (fun _ _ _ _ => (splayDepthBound_le_numNodes _).trans_eq
      (congrArg (fun n => n / 2) size))
  obtain ⟨_, _, _, _, execution, _, _⟩ :=
    real.functionExec spec capacity.positive
      (Implementation.splay_args keys left right (root (history.trees i)) (queries i))
      (history.heaps i) fits
      ⟨⟨rfl, rfl, current⟩, ⟨rfl, rfl, current.represented⟩, fits, memory.heapFits⟩
      ⟨rfl, rfl, current⟩ (history.entries i) memory
  obtain ⟨steps, measured⟩ := execution.exists_measured (programControl Implementation.program)
  exact measured_below capacity measured (history.run i lt) touched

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

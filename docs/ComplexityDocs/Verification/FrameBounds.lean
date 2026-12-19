/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Computability.Ram.Compiler.Language.Program.FrameBounds

/-!
# From call depth to physical words

Import `Complexity.Computability.Ram.Compiler.Language.Program.FrameBounds`.
A depth bound counts nested calls below the entry. To bound the stack in
words, include the entry and multiply by the compiled program's frame size.

## Empty query

An empty query can still have a preloaded input. Even when the body makes
no calls, dropping the entry frame would make the reservation too small.
This compares upper bounds on [physical space](ComplexityDocs/Verification/Space.html).
It does not assert that the execution touches every reserved word.
-/

namespace ComplexityDocs.Verification.FrameBounds

open Complexity.Program Ram.LanguageCompiler

variable {α β : Type} [Input α] [Output β] (p : Complexity.Program α β)

example (heap : Nat) :
    heap + p.frameBudget 0 = heap + Ram.ABI.frameSize (programControl p.source) ∧
    heap < heap + p.frameBudget 0 := by
  simp [frameBudget, Ram.ABI.frameSize]

/-!
## Keep a sharper stack bound

If splitting an interval gives a logarithmic nesting bound, use that
logarithm as the size argument of `frameBudget_affine`. The number of
sequential calls does not enter the comparison.
-/

example {d len : Nat} (depthLe : d ≤ 2 * Nat.log2 (len + 1) + 1) :
    p.frameBudget d ≤
      (2 * Ram.ABI.frameSize (programControl p.source)) * Nat.log2 (len + 1) +
        p.frameBudget 1 :=
  p.frameBudget_affine depthLe

/-!
## Reuse one depth bound for capacity and space

Here `n` measures the whole preloaded array. The heap bound must cover the
input reservation and temporary storage, even for a short query. Supply
`sizeLe` from the input representation. It lets the capacity proof use the
registered word count while the space conclusion still uses `n`.

Use uniform coefficients when applying this argument across inputs.
`MeasuredFootprint` supplies the arena representation, heap separation and
measured body at the admitted width. The same run retains its instruction
budget throughout the space comparison.
-/

example [RamInput α] {raw : α} {w cost heap d n ha hb a b : Nat}
    (measured : p.MeasuredFootprint raw w d cost heap)
    (sizeLe : n ≤ (RamInput.words raw).size)
    (heapLe : heap ≤ ha * n + hb) (depthLe : d ≤ a * n + b)
    (admitted : width (p.capacityOverheadPow (a + b + 1) 1) raw ≤ w) :
    p.RunsWithin raw w (p.invocationBound cost)
      ((ha + a * Ram.ABI.frameSize (programControl p.source)) * n +
        (hb + p.frameBudget b)) := by
  have frames := depth_succ_le_pow_of_affine
    (depthLe.trans (Nat.add_le_add_right (Nat.mul_le_mul_left a sizeLe) b))
  have capacity := p.capacity_of_depth_le_pow frames (Nat.le_refl _) admitted
  exact (measured.runsWithin (width_base admitted) capacity).mono
    (Nat.le_refl _) (p.heap_add_frameBudget_affine heapLe depthLe)

end ComplexityDocs.Verification.FrameBounds

/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/

import Examples.Language.PeakResources
import Examples.Language.TrimResources

/-!
# Publish a shared measurement at variable call depth

[Input reservation](ComplexityDocs/Verification/ReservedInput.html) ·
[Preloaded arrays](ComplexityDocs/Verification/ArrayPrefix.html) ·
[Stack words](ComplexityDocs/Verification/FrameBounds.html)

For the maximum of a slice, targeting time in the slice length makes
sense even for an empty query. The space model counts the whole input.
`Peak.footprint` checks the body at that reservation. It uses the same
recursive execution proof as the launch-level interface. `Peak.runs`
retains the logarithmic stack term. `Peak.resources` absorbs that term
into the backing array size.

Choose `TimeSpaceOParsed.of_input_space` for an identity parser when the
space scale is at most the registered word count. For another parser or a
larger scale, use `of_depth_bounds` with a separate `FramesFit` proof.
Use `of_depth_footprint` to compare the combined physical bound directly.
The existing `program_footprint` route remains available at fixed depth.
-/

namespace ComplexityDocs.Verification.DepthFootprint

open Complexity.Language.Examples Complexity.Program Complexity.BinarySplit Ram.LanguageCompiler

example : Peak.peakProgram.TimeSpaceOParsed some Peak.eligible
    (fun x => x.2.2) (fun x => x.1.size) := Peak.resources

example : Trim.scanProgram.TimeSpaceOParsed some (fun _ => True)
    Array.size Array.size := Trim.resources

/-!
At a fixed width, let a caller describe its own input domain and prove
admission and a maximum query length there. Only that length enters the
capacity proof. No choice of asymptotic coefficients can hide the cost
of invoking the function or the space of the entry frame.
-/

example {w longest : Nat} {valid : Array Nat × Nat × Nat → Prop}
    (domain : ∀ x, valid x → Peak.eligible x ∧ width 1 x ≤ w ∧ x.2.2 ≤ longest)
    (room : FunctionCapacity Peak.peakProgram.source Peak.peakProgram.fn w (depth longest)
      (Ram.LanguageCompiler.ArrayFunction.heapLimit w)) :
    Peak.peakProgram.TimeSpaceBoundParsed some valid w
      (fun x => Peak.peakProgram.invocationBound (work Peak.toll x.2.2))
      (fun x => 1 + x.1.size + Peak.peakProgram.frameBudget (depth x.2.2)) := by
  apply TimeSpaceBoundParsed.of_depth_footprint Peak.footprint
  intro raw input parsed legal
  obtain rfl := Option.some.inj parsed
  obtain ⟨ok, admitted, lengthLe⟩ := domain _ legal
  exact ⟨ok, admitted, room.mono_depth (Nat.clog_mono_right 2 lengthLe), le_rfl, le_rfl⟩

/-!
No affine heap reservation in the query length alone can meet the
initial representation for every legal slice. Pick an empty query
into an array as large as the proposed constant term. The cursor also
reserves the leading word. This is a property of this registered layout.
-/

example (a b : Nat) (cost : Array Nat × Nat × Nat → Nat) :
    ¬ Peak.peakProgram.DepthFootprintBound 1 (fun x => depth x.2.2) cost
      (fun x => a * x.2.2 + b) Peak.eligible := by
  intro body
  let xs := Array.replicate b 0
  have fits : Peak.eligible (xs, 0, 0) := Nat.zero_le _
  have initial := (body (xs, 0, 0) fits _ le_rfl).input.cursor_le
  change 1 + xs.size ≤ a * 0 + b at initial
  simp [xs] at initial

end ComplexityDocs.Verification.DepthFootprint

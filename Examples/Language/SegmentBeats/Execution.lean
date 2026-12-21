/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Examples.Language.SegmentBeats.Machine.Layer
import Complexity.Computability.Ram.Compiler.Language.Arena.Measured.MeasureCalls
import Complexity.Computability.Ram.Compiler.Language.Arena.Measured.BodyToll
import Complexity.Computability.Ram.Compiler.Language.Arena.Measured.ExecuteTactic

/-! # Compiled range chmin, charged by recursive visits

The reservation covers the preloaded arena, one entry frame, one frame
per recursive edge and a final slot shared by the three leaf helpers.
-/

namespace Complexity.Language.Examples.SegmentBeats

open Ram.LanguageCompiler

/-- One visit, with the child bodies charged separately. -/
def toll := body_toll% Beats.program Beats.chminId using
  [(Beats.routeId, routePrice.property), (Beats.lowerId, lowerPrice.property),
    (Beats.pullId, pullPrice.property)]

theorem layer_le (x y : Nat) : (layer x y).val ≤ x + y + toll := by
  simp only [toll, layer, callCost, Ram.LocalCompiler.Function.callSteps_eq]
  omega

variable {t : Views} {B w limit cursor p lo hi ql qr cap s n d : Nat} {h f : Heap}

/-- The return measurement consumes the exact child calls established
during the fold. Only this observation needs a physical word width. -/
theorem Visit.certified (run : Visit t B ql qr cap p lo hi h s f n d)
    (fit : Fits t w) (two : 2 < 2^w) (width : B ≤ 2^w)
    (fql : ql < 2^w) (fqr : qr < 2^w) (fc : cap < 2^w) :
    CallEvidence Beats.program Beats.chminId
      (Beats.chmin_args t.mx t.snd t.cnt t.sm p lo hi ql qr cap) h s f ∧
    (p < 2^w → lo < 2^w → hi < 2^w →
      Run t w limit cursor (d+1) p lo hi ql qr cap h (toll * n)) := by
  refine run.fold (fun p lo hi h _ _ n d =>
    p < 2^w → lo < 2^w → hi < 2^w →
    Run t w limit cursor (d+1) p lo hi ql qr cap h (toll * n)) ?_ ?_ ?_
  all_goals
    intros
    intro fp flo fhi
    arena_measure +calls [(routePrice.property, route_eval),
      (lowerPrice.property, Lower.eval), (pullPrice.property, Pull.eval)]
      recursive CallEvidence.success using [fit]
    case budget => ram_bound [toll]

/-- A single pair of stack slots suffices at a terminal visit, including
the helper calls. Siblings reuse the same descendant slots. -/
theorem Visit.measured (run : Visit t B ql qr cap p lo hi h s f n d)
    (fit : Fits t w) (two : 2 < 2^w) (width : B ≤ 2^w)
    (fp : p < 2^w) (flo : lo < 2^w) (fhi : hi < 2^w)
    (fql : ql < 2^w) (fqr : qr < 2^w) (fc : cap < 2^w) :
    Run t w limit cursor (d+1) p lo hi ql qr cap h (toll * n) :=
  (run.certified (limit := limit) (cursor := cursor) fit two width fql fqr fc).2 fp flo fhi

/-- Include initialization, entry, return and halt in every public charge. -/
def price (visits : Nat) :=
  Ram.LocalCompiler.Function.callSteps (programControl Beats.program)
    (lowerFunc Beats.program Beats.chminId) (toll * visits + 2) + 1

theorem price_affine (visits : Nat) : price visits = toll * visits + price 0 := by
  simp only [price, Ram.LocalCompiler.Function.callSteps_eq, Nat.mul_zero]
  omega

/-- The stack reservation in the actual launch, above the input heap. -/
def storage (heapLimit depth : Nat) :=
  heapLimit + (depth + 1 + 1) * Ram.ABI.frameSize (programControl Beats.program)

/-- A visit includes even a disjoint return. Absorb one launch into its
root charge when summing independent online invocations. -/
theorem Visit.price_le (run : Visit t B ql qr cap p lo hi h s f n d) :
    price n ≤ (toll + price 0) * n := by
  have pos : 1 ≤ n := by cases run <;> omega
  rw [price_affine n, Nat.add_mul]
  exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ pos) _

/-- Four arrays of length 2*n plus any preloaded overhead. The stack uses
a shared slot per level, bounded by the leaf count even for one leaf. -/
theorem storage_linear (height overhead : Nat) :
    storage (8 * 2^height + overhead) height ≤
      (8 + 2 * Ram.ABI.frameSize (programControl Beats.program)) * 2^height + overhead := by
  have small : height + 1 + 1 ≤ 2 * 2^height := by
    have : height < 2^height := Nat.lt_two_pow_self
    omega
  have paid := Nat.mul_le_mul_right (Ram.ABI.frameSize (programControl Beats.program)) small
  rw [Nat.mul_right_comm 2] at paid
  unfold storage
  rw [Nat.add_mul 8]
  omega

/-- Reserve the tree height once even when a particular update prunes
early. The same physical interval bounds every actual access. -/
theorem Visit.executeAt (run : Visit t B ql qr cap p lo hi h s f n d)
    {placement : Nat → Ram.Word w} {entry : Ram.Source.State w} {height : Nat}
    (depth : d ≤ height) (width : B ≤ 2^w)
    (launch : FunctionArenaLaunch Beats.program Beats.chminId (height+1) limit placement
      (Beats.chmin_args t.mx t.snd t.cnt t.sm p lo hi ql qr cap) h cursor entry) :
    ∃ out : FunctionArenaExecution Beats.program Beats.chminId (height+1) limit placement
        (Beats.chmin_args t.mx t.snd t.cnt t.sm p lo hi ql qr cap) h entry,
      (out.value = s ∧ out.heap = f) ∧ out.cursor = cursor ∧ out.result.steps ≤ price n ∧
      ∀ address ∈ out.heapAccesses, address.toNat < storage limit height := by
  ram_execute launch using run.certified as out post same paid
  exact ⟨out, post, same, paid, fun _ member => out.heapAccesses_below member⟩

/-- Publish the very execution whose sum and heap are specified by the trace. -/
theorem Visit.execute (run : Visit t B ql qr cap p lo hi h s f n d)
    {placement : Nat → Ram.Word w} {entry : Ram.Source.State w} (width : B ≤ 2^w)
    (launch : FunctionArenaLaunch Beats.program Beats.chminId (d+1) limit placement
      (Beats.chmin_args t.mx t.snd t.cnt t.sm p lo hi ql qr cap) h cursor entry) :
    ∃ out : FunctionArenaExecution Beats.program Beats.chminId (d+1) limit placement
        (Beats.chmin_args t.mx t.snd t.cnt t.sm p lo hi ql qr cap) h entry,
      (out.value = s ∧ out.heap = f) ∧ out.cursor = cursor ∧ out.result.steps ≤ price n := by
  obtain ⟨out, post, same, paid, _⟩ := run.executeAt le_rfl width launch
  exact ⟨out, post, same, paid⟩

-- The arguments fit at launch, but the visit's bound on intermediate
-- arithmetic still needs a justification at this word width.
example (run : Visit t B ql qr cap p lo hi h s f n d)
    {placement : Nat → Ram.Word w} {entry : Ram.Source.State w} (width : B ≤ 2^w)
    (launch : FunctionArenaLaunch Beats.program Beats.chminId (d+1) limit placement
      (Beats.chmin_args t.mx t.snd t.cnt t.sm p lo hi ql qr cap) h cursor entry) :
    ∃ out : FunctionArenaExecution Beats.program Beats.chminId (d+1) limit placement
        (Beats.chmin_args t.mx t.snd t.cnt t.sm p lo hi ql qr cap) h entry,
      (out.value = s ∧ out.heap = f) ∧ out.cursor = cursor ∧ out.result.steps ≤ price n := by
  fail_if_success
    clear width
    ram_execute launch using run.certified as out post same paid
  ram_execute launch using run.certified as out post same paid
  exact ⟨out, post, same, paid⟩

end Complexity.Language.Examples.SegmentBeats

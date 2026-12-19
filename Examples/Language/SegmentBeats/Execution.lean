/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Examples.Language.SegmentBeats.Machine.Layer
import Complexity.Computability.Ram.Compiler.Language.ArgumentTactic

/-! # Compiled range chmin, charged by recursive visits

The reservation covers the preloaded arena, one entry frame, one frame
per recursive edge and a final slot shared by the three leaf helpers.
-/

namespace Complexity.Language.Examples.SegmentBeats

open Ram.LanguageCompiler

/-- One visit, with the child bodies charged separately. -/
def toll := (layer 0 0).val

theorem layer_le (x y : Nat) : (layer x y).val ≤ x + y + toll := by
  simp only [toll, layer, callCost, Ram.LocalCompiler.Function.callSteps_eq]
  omega

variable {t : Views} {B w limit cursor p lo hi ql qr cap s n d : Nat} {h f : Heap}

/-- A single pair of stack slots suffices at a terminal visit, including
the helper calls. Siblings reuse the same descendant slots. -/
theorem Visit.measured (run : Visit t B ql qr cap p lo hi h s f n d)
    (fit : Fits t w) (two : 2 < 2^w) (width : B ≤ 2^w)
    (fp : p < 2^w) (flo : lo < 2^w) (fhi : hi < 2^w)
    (fql : ql < 2^w) (fqr : qr < 2^w) (fc : cap < 2^w) :
    Run t w limit cursor (d+1) p lo hi ql qr cap h (toll * n) := by
  induction run with
  | skip mx snd fx fa act sm fs =>
    rw [Nat.mul_one]
    exact (layer 0 0).property fit two width fp flo fhi fql fqr fc mx snd fx fa
      (fun _ => ⟨_, sm, fs⟩) (by rw [act]; simp) (fun ne => False.elim (ne act))
  | cut mx snd fx fa act update =>
    rw [Nat.mul_one]
    exact (layer 0 0).property fit two width fp flo fhi fql fqr fc mx snd fx fa
      (by rw [act]; simp) (fun _ => ⟨_, _, update⟩) (fun _ ne => False.elim (ne act))
  | @split p lo hi h x a sl sr h₁ h₂ h₃ h₄ ls rs f nl nr dl dr mx snd fx fa act
      indices pushL pushR left right join ihL ihR =>
    have mid : middle lo hi < 2^w := by unfold middle; omega
    have first := ihL (by omega) flo mid
    have second := ihR (by omega) mid fhi
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
    refine ArenaReturns.mono ?_ (layer_le (toll * nl) (toll * nr))
    exact (layer (toll * nl) (toll * nr)).property fit two width fp flo fhi fql fqr fc mx snd fx fa
      (by rw [act]; simp) (by rw [act]; simp)
      (fun _ _ => ⟨indices, sl, sr, h₁, h₂, h₃, h₄, ls, rs, f, nl, nr, dl, dr,
        pushL, pushR, left, right, join, first, second, by omega, by omega⟩)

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
  ram_arguments using launch.arguments
  have fit : Fits t w := by constructor <;> assumption
  have body := run.measured (limit := limit) (cursor := cursor) fit launch.two_lt_wordBound
    width (by assumption) (by assumption) (by assumption) (by assumption)
    (by assumption) (by assumption)
  obtain ⟨out, post, same, paid⟩ := ArenaReturns.execute
    (body.mono_depth (Nat.succ_le_succ depth)) (chmin_total run) launch ⟨rfl, rfl⟩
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

end Complexity.Language.Examples.SegmentBeats

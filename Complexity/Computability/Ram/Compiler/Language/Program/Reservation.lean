/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Computability.Ram.Compiler.Language.Program.DepthFootprint
import Complexity.Computability.Ram.Compiler.Language.Program.ReservedBases

/-!
# Measuring a program with additional heap space

The reservation includes the preloaded heap and the extra cells that
may be live at the same time. The returned cursor is separate so a
temporary reservation can be released before the result is observed.
-/

namespace Complexity.Program

open Ram.LanguageCompiler ArrayFunction

universe u v
variable {α : Type u} {β : Type v} [Input α] [RamInput α] [Output β]

/-- A registered argument may be the requested buffer length. The base
policy suffices if the preloaded cursor is covered by the encoding size.
An arbitrary input layout must justify this last comparison separately. -/
theorem RamInput.reserve_word {x : α} {n overhead w : Nat}
    (admitted : width overhead x ≤ w)
    (small : RamInput.cursor x ≤ (RamInput.words x).size + 1)
    (present : n ∈ RamInput.words x) :
    RamInput.cursor x + n ≤ heapLimit w := by
  have upper : n ≤ inputMax (RamInput.words x) :=
    List.le_max?_getD_of_mem (by simpa using present)
  have room := size_add_max_lt_heapLimit (width_base admitted)
  omega

/-- Measure all steps under a peak capacity. The full reserved interval,
including any empty input objects, must fit below the stack. -/
theorem DepthFootprintBound.of_reservation [ReservedBases α]
    {p : Complexity.Program α β} {eligible : α → Prop}
    {depth cost extra last : α → Nat} {overhead : Nat}
    (room : ∀ x, eligible x → ∀ w, width overhead x ≤ w →
      RamInput.cursor x + extra x ≤ heapLimit w)
    (body : ∀ x, eligible x → ∀ w, width overhead x ≤ w →
      ArenaReturns p.source w (RamInput.cursor x + extra x) (depth x)
        (p.source.body p.fn) ⟨p.args x, Input.heap x⟩ (RamInput.cursor x)
        (last x) (cost x)) :
    p.DepthFootprintBound overhead depth cost
      (fun x => RamInput.cursor x + extra x) eligible := by
  intro x ok w admitted
  have capacity := room x ok w admitted
  have original := RamInput.arena x w (width_base admitted)
  refine MeasuredFootprint.of_returns capacity ?_ (body x ok w admitted)
  exact original.restrict_limit (Nat.le_add_right _ _) capacity fun _ _ found _ =>
    (ReservedBases.base x w found).trans (Nat.le_add_right _ _)

end Complexity.Program

/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Computability.Ram.Compiler.Language.Arena.Measured.Return
import Complexity.Computability.Ram.Compiler.Language.Program.MeasuredFootprint
import Complexity.Computability.Ram.Compiler.Language.Session.Regions

/-!
# Measuring a returning body in a reserved heap prefix

The input representation can use a smaller heap limit than the machine's
stack base. The measured body must respect that limit throughout execution.
-/

namespace Ram.LanguageCompiler

open Complexity.Language

/-- Restrict the arena to its initial reservation. The last stored word
bounds each nonempty object. An empty object's base still has to satisfy
the endpoint bound of `Source.ArrayAt`. -/
theorem ArenaRep.at_cursor {w cursor limit : Nat} {placement : Nat → Word w}
    {heap : Heap} {entry : Source.State w}
    (arena : ArenaRep placement cursor limit heap entry)
    (empty : ∀ {id obj}, heap.objects[id]? = some obj →
      (heapObjectWords placement obj).size = 0 → (placement id).toNat ≤ cursor) :
    ArenaRep placement cursor cursor heap entry :=
  arena.restrict_limit le_rfl arena.cursor_le fun _ _ found => empty found

end Ram.LanguageCompiler

namespace Complexity.Program

open Language Ram.LanguageCompiler

universe u v
variable {α : Type u} {β : Type v} [Input α] [Output β] [RamInput α]

/-- Reuse a measured return at the chosen heap limit. Only the exact final
cursor is forgotten. The same execution supplies readiness and core steps. -/
theorem MeasuredFootprint.of_returns
    {program : Complexity.Program α β} {raw : α} {w depth cost heapWords last : Nat}
    (separated : heapWords ≤ Ram.LanguageCompiler.ArrayFunction.heapLimit w)
    (input : ArenaRep (RamInput.placement raw w) (RamInput.cursor raw) heapWords
      (Input.heap raw) (RamInput.entry raw w))
    (body : ArenaReturns program.source w heapWords depth (program.source.body program.fn)
      ⟨program.args raw, Input.heap raw⟩ (RamInput.cursor raw) last cost) :
    program.MeasuredFootprint raw w depth cost heapWords := by
  refine ⟨separated, input, body.mono_post ?_⟩
  rintro _ _ _ _ ⟨value, returned, _, bound⟩
  exact ⟨value, returned, bound⟩

end Complexity.Program

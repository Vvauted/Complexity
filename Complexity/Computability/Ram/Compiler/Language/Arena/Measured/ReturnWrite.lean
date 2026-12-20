/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Computability.Ram.Compiler.Language.Arena.Measured.Return
import Complexity.Computability.Ram.Compiler.Language.Arena.Measured.Buffer

/-!
# A measured store before a returning continuation

The store preserves the cursor and supplies its actual heap to the continuation.
The continuation may advance the cursor before returning.
-/

namespace Ram.LanguageCompiler

open Complexity.Language

/-- Charge a successful typed write and sequence dispatch before the remaining
work. The continuation starts with the original locals and the updated heap. -/
theorem ArenaReturns.write_then
    {signatures : List Signature} {program : Complexity.Language.Program signatures}
    {Γ : List Ty} {result : Ty} {entry : Complexity.Language.State Γ}
    {w limit depth cursor last price : Nat}
    {kind : CellTy} {buffer : Atom Γ (.buffer kind)} {index : Atom Γ .nat}
    {value : Atom Γ kind.toTy} {heap : Heap}
    {rest : Complexity.Language.Stmt signatures Γ result}
    (written : entry.heap.write (buffer.eval entry.locals) (index.eval entry.locals)
      (kind.ofValue (value.eval entry.locals)) = .ok heap)
    (bufferFits : ValueFits w (buffer.eval entry.locals))
    (valueFits : ValueFits w (value.eval entry.locals))
    (tail : ArenaReturns program w limit depth rest ⟨entry.locals, heap⟩ cursor last price) :
    ArenaReturns program w limit depth (.seq (.write buffer index value) rest) entry cursor last
      (writeCodeSize + 2 + price) := by
  obtain ⟨_, _, _, indexBound, _⟩ := Heap.write_eq_ok_iff.mp written
  apply ArenaMeasured.seq
  refine ArenaMeasured.write written bufferFits (indexBound.trans bufferFits) valueFits
    (tail.mono_post ?_)
  rintro _ _ _ _ ⟨v, rfl, rfl, paid⟩
  exact ⟨v, rfl, rfl, Nat.add_le_add_left paid _⟩

end Ram.LanguageCompiler

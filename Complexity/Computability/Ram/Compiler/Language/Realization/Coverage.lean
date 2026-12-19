/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Language.CallsWithin
import Complexity.Computability.Ram.Compiler.Language.Realization.Finite

/-!
# Range preservation at a function entry

Choose any set of slots containing the entry and closed under direct
calls. Slots outside it do not participate in the word-range proof.
The enclosing program, including the code and layout of every slot,
remains unchanged.
-/

namespace Ram.LanguageCompiler

open Complexity.Language

variable {signatures : List Signature}

/-- Each function in a call-closed cover belongs to the range-preserving
fragment. This condition by itself permits nonterminating recursion. -/
def RangeClosedAt (w : Nat) (program : Complexity.Language.Program signatures)
    (fn : Fin signatures.length) : Prop :=
  ∃ included : Fin signatures.length → Prop, included fn ∧
    ∀ i, included i → RangePreserving w (program.body i) ∧
      (program.body i).CallsWithin included

/-- Reuse a full-table certificate without recomputing any call edges. -/
theorem RangeClosedAt.of_all {w : Nat} {program : Complexity.Language.Program signatures}
    {fn : Fin signatures.length} (bodies : ∀ i, RangePreserving w (program.body i)) :
    RangeClosedAt w program fn :=
  ⟨fun _ => True, trivial, fun i _ => ⟨bodies i, .all _⟩⟩

/-- Recover a realization of this exact successful return, retaining its
final locals and cell ranges. Closure is used only at actual call sites. -/
theorem RangeClosedAt.realize {w : Nat} {program : Complexity.Language.Program signatures}
    {fn : Fin signatures.length} (cover : RangeClosedAt w program fn)
    {args : Env signatures[fn].params} {heap : Heap}
    {finish : Complexity.Language.State signatures[fn].params}
    {value : Value signatures[fn].result}
    (positive : 0 < w) (locals : EnvFits w args) (cells : HeapFits w heap)
    (execution : Complexity.Language.Exec program (program.body fn) ⟨args, heap⟩
      finish (.returned value)) :
    ∃ depth, RealizedExec program w depth (program.body fn) ⟨args, heap⟩
      finish (.returned value) ∧ EnvFits w finish.locals ∧ HeapFits w finish.heap := by
  obtain ⟨inside, root, closed⟩ := cover
  obtain ⟨fragment, calls⟩ := closed fn root
  exact RealizedExec.exists_of_exec_in positive closed execution fragment calls trivial locals cells

end Ram.LanguageCompiler

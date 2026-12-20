/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Computability.Ram.Compiler.Language.WorkDepth

/-!
# Work and depth at a function entry

The entry budget includes the two return-flag initialization instructions.
Keeping their lower bound explicit prevents natural subtraction from
accepting a budget that cannot pay for initialization.
-/

namespace Ram.LanguageCompiler

open Complexity.Language

/-- The full work allowance at this entry pays for initialization and
the remaining body. Initialization uses no internal call frame. -/
structure EntryWorkDepth {signatures : List Signature} {Γ : List Ty} {result : Ty}
    (program : Complexity.Language.Program signatures)
    (stmt : Complexity.Language.Stmt signatures Γ result)
    (entry : Complexity.Language.State Γ) (work depth : Nat) : Prop where
  initialization : 2 ≤ work
  body : StmtWorkDepth program stmt entry (work - 2) depth

variable {signatures : List Signature} {program : Complexity.Language.Program signatures}

/-- Charge initialization once and compare both allowances at the same entry. -/
theorem EntryWorkDepth.of_body {Γ : List Ty} {result : Ty}
    {stmt : Complexity.Language.Stmt signatures Γ result}
    {entry : Complexity.Language.State Γ} {work bound work' bound' : Nat}
    (h : StmtWorkDepth program stmt entry work bound)
    (budget : work + 2 ≤ work') (capacity : bound ≤ bound') :
    EntryWorkDepth program stmt entry work' bound' :=
  ⟨(Nat.le_add_left 2 work).trans budget, h.mono (Nat.le_sub_of_add_le budget) capacity⟩

/-- Assemble the entry proofs on the original function domain. -/
theorem FunctionWorkDepth.of_entry {fn : Fin signatures.length}
    {pre : Env signatures[fn].params → Heap → Prop}
    {work bound : Env signatures[fn].params → Heap → Nat}
    (body : ∀ args heap, pre args heap →
      EntryWorkDepth program (program.body fn) ⟨args, heap⟩ (work args heap) (bound args heap)) :
    FunctionWorkDepth program fn pre work bound := by
  have charged := FunctionWorkDepth.of_stmt (program := program) (fn := fn)
    (pre := pre) (work := fun args heap => work args heap - 2) (bound := bound)
    (fun args heap input => (body args heap input).body)
  exact charged.mono_bound
    (fun args heap input => (Nat.sub_add_cancel (body args heap input).initialization).le)
    (fun _ _ _ => Nat.le_refl _)

end Ram.LanguageCompiler

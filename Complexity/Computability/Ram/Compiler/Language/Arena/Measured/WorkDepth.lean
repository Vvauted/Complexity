/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Computability.Ram.Compiler.Language.Arena.Measured.Return
import Complexity.Computability.Ram.Compiler.Language.Arena.Realization.TransferDepth
import Complexity.Computability.Ram.Compiler.Language.WorkDepth

/-!
# Conditional bounds from a measured return

One measured execution supplies the core count and sufficient call depth
for the same statement and entry. Each conditional claim still requires
a realized execution at the width being considered.
-/

namespace Ram.LanguageCompiler

open Complexity.Language

/-- Bound the statement at this exact entry. Function initialization is
charged separately by `FunctionWorkDepth.of_stmt`. -/
theorem ArenaReturns.workDepth {signatures : List Signature}
    {program : Complexity.Language.Program signatures} {Γ : List Ty} {result : Ty}
    {stmt : Complexity.Language.Stmt signatures Γ result}
    {entry : Complexity.Language.State Γ} {w limit depth cursor last bound : Nat}
    (measured : ArenaReturns program w limit depth stmt entry cursor last bound) :
    StmtWorkDepth program stmt entry bound depth := by
  obtain ⟨_, _, _, _, _, ready, cost, _, _, _, le⟩ := measured
  refine ⟨?_, ready.depthBound⟩
  intro _ _ _ _ _ _ price
  exact ((price.arena limit cursor).deterministic cost).le.trans le

end Ram.LanguageCompiler

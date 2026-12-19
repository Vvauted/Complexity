/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Language.Linking.Basic
import Complexity.Computability.Ram.Compiler.Language.Realization.Finite

/-!
# Range checks through linked calls

Relocating a call changes its target index. Its argument and continuation
checks are identical. The corresponding body remains a separate obligation
in the target table.
-/

namespace Ram.LanguageCompiler.RangePreserving

open Complexity.Language

variable {source target : List Signature} {w : Nat} {Γ : List Ty} {result : Ty}

/-- A signature equality transports the statement, leaving the checks
on the actual argument expressions and continuation intact. -/
theorem callOfEq_iff {fn : Fin source.length} {sig : Signature}
    (same : source[fn] = sig) (args : Args Γ sig.params)
    (body : Complexity.Language.Stmt source (sig.result :: Γ) result) :
    RangePreserving w (Complexity.Language.Stmt.callOfEq fn same args body) ↔
      ArgsBounded w args ∧ RangePreserving w body := by
  cases same
  rfl

/-- Renaming preserves the local range check even for nested calls. -/
theorem renameCalls_iff (map : SignatureMap source target)
    (stmt : Complexity.Language.Stmt source Γ result) :
    RangePreserving w (stmt.renameCalls map) ↔ RangePreserving w stmt := by
  induction stmt <;>
    simp_all only [Complexity.Language.Stmt.renameCalls, RangePreserving, callOfEq_iff]

end Ram.LanguageCompiler.RangePreserving

/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Language.Tactic.Effects
import Complexity.Language.Verification.PathRules

/-!
# Loads and stores in a total source proof

Choose the WP rule by the reached statement. Successful effects and
the resulting heap are determined by the same operation prover used
between calls in a paired resource proof.
-/

namespace Complexity.Language.SourcePath

open Lean Elab Tactic

/-- Follow a reached load or store. Keep explicitly selected read rules
first and generate a successor only when the typed operation is known. -/
def accessStep (ctx : MkSimpContextResult) (indexed : Array Lean.Expr)
    (write : Bool) : TacticM MVarId := do
  let rule := if write then ``TotalWP.write else ``TotalWP.read
  advanceAccess ctx rule write indexed

end Complexity.Language.SourcePath

/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Computability.Ram.Compiler.Language.Arena.Measured
import Lean.LabelAttribute

/-!
# Scoped source operation certificates

The attributes store theorem names in Lean's scoped environment. Registration
checks the outer contract and body projection. The wrapper tactics check the
actual program, function, call state and hypotheses at each use.
-/

namespace Complexity.Program.WrapperTactic

open Lean

/-- Recover the selected function without unfolding a source program. -/
def bodyFunction? (body : Lean.Expr) : Option Lean.Expr := Id.run do
  let body := body.consumeMData.headBeta.consumeMData
  if body.isAppOf ``Language.Program.body then return some body.getAppArgs[2]!
  if let .proj ``Language.Program 0 _ := body.getAppFn then
    return some body.getAppArgs[0]!
  return none

private def registerCertificates (attr contract : Name) (position : Nat) :
    IO LabelExtension := do
  let ext ← mkLabelExt attr
  registerBuiltinAttribute {
    name := attr
    descr := s!"Register a {contract} theorem for program wrappers"
    add := fun decl stx kind => do
      Attribute.Builtin.ensureNoArgs stx
      let .thmInfo info ← getConstInfo decl
        | throwError "expected a theorem for [{attr}]"
      let result := info.type.getForallBody.consumeMData.headBeta.consumeMData
      unless result.isAppOf contract &&
          (bodyFunction? result.getAppArgs[position]!).isSome do
        throwError "expected {contract} on a selected source program body"
      ext.add decl kind
    erase := fun decl =>
      modifyEnv fun env => ext.modifyState env (·.erase decl)
  }
  return ext

/-- `[program_cost]` registers a function cost bound for a selected body. -/
initialize costRegistry : LabelExtension ←
  registerCertificates `program_cost ``Ram.LanguageCompiler.FunctionArenaCostBound 5

/-- `[program_measured]` registers an execution measurement for a selected body. -/
initialize measuredRegistry : LabelExtension ←
  registerCertificates `program_measured ``Ram.LanguageCompiler.ArenaMeasured 7

end Complexity.Program.WrapperTactic

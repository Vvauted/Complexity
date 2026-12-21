/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Language.Syntax.Induction.Paths
import Lean.ReservedNameAction
import Lean.AddDecl

/-!
# Induction for source actions

For the action `P.f` and a successful observation `ok`, use
`induction ok using P.f.induct_eval`. Each handler describes one
returning branch of the source body. Self calls supply both the
successful equation and the recursive hypothesis at its actual heap.
A proof of totality on a domain still requires a separate argument.

The companion `P.f.induct_cert` presents each reached call as
`CallEvidence`. Use `call.post contract input` to recover a proved
postcondition there, or `call.success` for the source equation.

As with the native functional induction rules, the declaration is
constructed only when its name is requested.
-/

namespace Complexity.Language.Syntax.Induction

open Lean Meta

/-- Publish a lookup candidate without forcing a theorem. A fresh Lean
process takes its snapshot of reserved name predicates before running
package initializers. The persistent alias makes the name discoverable
in that process as well. The action below still verifies the header. -/
def publish (base : Name) (source : Name := base) : Lean.Elab.Command.CommandElabM Unit := do
  for suffix in [`induct_eval, `induct_cert] do
    let name := base ++ suffix
    let env ← getEnv
    if env.contains name || !(getAliases env name false).isEmpty then
      throwReservedNameNotAvailable base name
    modifyEnv fun env => addAlias env name (source ++ suffix)

private structure Request where
  info : FunctionInfo
  table : Array FunctionInfo
  anchor : Name
  certified : Bool

/-- Use the frontend's registered source table. An arbitrary Lean
function with a similar name does not qualify. -/
private def request? (env : Environment) (name : Name) : Option Request := do
  let .str base suffix := name | none
  guard (suffix == "induct_eval" || suffix == "induct_cert")
  let family := base.getPrefix
  let table ← getProgramInfo? env (family ++ `program)
  let info ← table.find? fun f => family ++ f.name == base
  let source ← info.source?
  guard (source.family == family && source.name == info.name)
  let anchor := base.appendAfter "_contract"
  guard (env.contains anchor)
  return ⟨info, table, anchor, suffix == "induct_cert"⟩

/-- Install one checked theorem. The selected anchor follows the source
bodies, names and argument adapters in the declaration order. -/
private def realize (req : Request) (name : Name) : MetaM Unit :=
  realizeConst req.anchor name do
    let entry ← Entry.read req.info
    let table ← req.table.mapM Entry.read
    let (type, value) ← generate entry table req.certified
    addDecl <| .thmDecl { name, levelParams := [], type, value }

initialize
  registerReservedNamePredicate fun env name => (request? env name).isSome
  registerReservedNameAction fun name => do
    let some req := request? (← getEnv) name | return false
    MetaM.run' (realize req name)
    return true

end Complexity.Language.Syntax.Induction

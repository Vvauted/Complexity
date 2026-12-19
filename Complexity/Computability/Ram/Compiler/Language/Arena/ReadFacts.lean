/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Computability.Ram.Compiler.Language.Arena.ReadRange

/-!
# Local range evidence for a successful natural buffer read

Specialize a read contract directly, or transport an array bound through
an observation at the current heap. The bound need not be a word limit.
-/

namespace Ram.LanguageCompiler.ReadFacts

open Complexity.Language

private theorem ofContents {heap : Heap} {xs : Buffer .nat} {i v : Nat}
    (loaded : heap.read xs i = .ok v) {a : Array Nat} (obs : xs.Contents heap a)
    (bound : Nat) (small : ∀ j (hj : j < a.size), a[j] < bound) : v < bound := by
  obtain ⟨hi, rfl⟩ := obs.getElem_of_read loaded
  exact small i hi

private theorem ofContract {heap : Heap} {xs : Buffer .nat} {i v : Nat}
    (loaded : heap.read xs i = .ok v) (bound : Nat)
    (small : ∀ {j x : Nat}, heap.read xs j = .ok x → x < bound) : v < bound :=
  small loaded

open Lean Meta

/-- Recognize a strict upper bound without moving a bound variable out of scope. -/
private def upper? (type : Lean.Expr) : Option Lean.Expr := do
  let type := type.consumeMData
  guard (type.isAppOfArity ``LT.lt 4 || type.isAppOfArity ``Nat.lt 2)
  let bound := type.appArg!
  guard (!bound.hasLooseBVars)
  return bound

/-- Compare the complete premise, including the array access or read equation. -/
private def addBound (facts : Array (Lean.Expr × Lean.Expr)) (rule type proof : Lean.Expr) :
    MetaM (Array (Lean.Expr × Lean.Expr)) := do
  let some bound := upper? type.getForallBody | return facts
  unless ← isDefEq (← inferType bound) (mkConst ``Nat) do return facts
  if ← facts.anyM fun (b, _) => isDefEq b bound then return facts
  let applied := mkApp rule bound
  unless ← isDefEq (← inferType applied).bindingDomain! type do return facts
  let result ← instantiateMVars (mkApp applied proof)
  if result.hasMVar then return facts
  return facts.push (bound, result)

/-- Given a proof of `heap.read xs i = .ok v` for a natural buffer, return
one proof of `v < bound` per definitionally distinct upper bound from local
universal read contracts and matching contents with pointwise bounds.
Contracts precede contents. Search leaves caller metavariables untouched. -/
def deriveAll (loaded : Lean.Expr) : MetaM (Array Lean.Expr) := withoutModifyingState do
  withNewMCtxDepth do
    let loaded ← instantiateMVars loaded
    let type ← instantiateMVars (← inferType loaded)
    if loaded.hasMVar || type.hasMVar then return #[]
    let some (_, lhs, rhs) := type.eq? | return #[]
    let_expr Heap.read heap kind xs _ := lhs | return #[]
    let_expr Except.ok _ _ _ := rhs | return #[]
    unless ← isDefEq kind (mkConst ``CellTy.nat) do return #[]
    let contract ← mkAppM ``ofContract #[loaded]
    let mut facts := #[]
    let mut observations := #[]
    let mut bounds := #[]
    for decl in ← getLCtx do
      let t ← instantiateMVars decl.type
      if t.hasMVar then continue
      if t.isForall then
        match t.getForallArity with
        | 3 =>
          -- Compare coordinates before conversion can reduce two reads to the same outcome.
          let premise := t.bindingBody!.bindingBody!.bindingDomain!
          let some (_, read, _) := premise.eq? | continue
          let_expr Heap.read h _ view _ := read | continue
          if h.hasLooseBVars || view.hasLooseBVars then continue
          unless ← isDefEq h heap <&&> isDefEq view xs do continue
          facts ← addBound facts contract t decl.toExpr
        | 2 => bounds := bounds.push (t, decl.toExpr)
        | _ => pure ()
      else
        let_expr Buffer.Contents _ view h _ := t | continue
        if ← isDefEq h heap <&&> isDefEq view xs then
          observations := observations.push decl.toExpr
    for obs in observations do
      let rule ← mkAppM ``ofContents #[loaded, obs]
      for (t, small) in bounds do
        facts ← addBound facts rule t small
    return facts.map Prod.snd

/-- First matching local range proof, preferring universal read contracts. -/
def derive? (loaded : Lean.Expr) : MetaM (Option Lean.Expr) := do
  return (← deriveAll loaded)[0]?

end Ram.LanguageCompiler.ReadFacts

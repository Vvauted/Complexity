/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Language.Heap

/-!
# Supplying a current view for one buffer access

The read and write specifications share a dependent pair of witnesses.
`view_access` supplies both from local facts and leaves the continuation intact.
-/

namespace Complexity.Language

private theorem accessOfContents {kind : CellTy} {xs : Buffer kind} {h : Heap}
    {i : Nat} {K : (a : Array (CellValue kind)) → i < a.size → Prop}
    {a : Array (CellValue kind)} (seen : xs.Contents h a) (hi : i < a.size)
    (next : K a hi) :
    ∃ b : Array (CellValue kind), ∃ hj : i < b.size, xs.Contents h b ∧ K b hj :=
  ⟨a, hi, seen, next⟩

open Lean Meta Elab Tactic

/-- Supply the contents and index proof for one generated read or write.
Use an observation at the requested heap and a local bound on the array
size (possibly before a set) or the buffer length. Leave only the instantiated
continuation on success, and fail if no such pair is available. -/
elab "view_access" : tactic => withoutRecover <| focus <| withMainContext do
  for decl in (← getLCtx).decls.toArray.reverse do
    let some decl := decl | continue
    if decl.isImplementationDetail || !decl.type.isAppOf ``Buffer.Contents then continue
    let seen ← Term.exprToSyntax decl.toExpr
    if ← tryTactic (evalTactic (← `(tactic| (
        refine accessOfContents $seen ?_ ?_
        solve
        | assumption
        | simp only [Array.size_set]; assumption
        | rw [Buffer.Contents.size_eq $seen]; assumption)))) then return
  throwError "view_access requires a matching buffer observation and index bound"

end Complexity.Language

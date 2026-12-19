/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Language.Basic

/-!
# Static call coverage

A statement stays inside a set of function slots if it names only
those slots at every call site, including in continuations. This is a
syntactic over-approximation. It needs no termination argument.
-/

namespace Complexity.Language.Stmt

variable {signatures : List Signature} {Γ : List Ty} {result : Ty}

/-- Every direct call in the statement targets an included slot. -/
def CallsWithin (included : Fin signatures.length → Prop) :
    {Γ : List Ty} → {result : Ty} → Stmt signatures Γ result → Prop
  | _, _, .skip | _, _, .assign .. | _, _, .write .. | _, _, .ret .. => True
  | _, _, .letPrim _ body => CallsWithin included body
  | _, _, .alloc _ _ body => CallsWithin included body
  | _, _, .scope body => CallsWithin included body
  | _, _, .read _ _ body => CallsWithin included body
  | _, _, .readNode _ body => CallsWithin included body
  | _, _, .consNode _ _ body => CallsWithin included body
  | _, _, .slice _ _ _ body => CallsWithin included body
  | _, _, .call fn _ body => included fn ∧ CallsWithin included body
  | _, _, .seq first second => CallsWithin included first ∧ CallsWithin included second
  | _, _, .ite _ yes no => CallsWithin included yes ∧ CallsWithin included no
  | _, _, .matchOption _ absent present =>
      CallsWithin included absent ∧ CallsWithin included present
  | _, _, .while guard body => CallsWithin included guard ∧ CallsWithin included body

/-- Taking all slots needs no inspection of a statement by the caller. -/
theorem CallsWithin.all (stmt : Stmt signatures Γ result) :
    stmt.CallsWithin (fun _ => True) := by
  induction stmt <;> simp_all only [CallsWithin, and_self]

end Complexity.Language.Stmt

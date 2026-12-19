/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Examples.Language.SuffixAutomaton.Machine.Entry

/-! # Readiness callbacks for the extension body -/

namespace Complexity.Language.Examples.SuffixAutomaton

open Ram.LanguageCompiler

/-- Keep the concrete execution abstract until a leaf is reached. -/
def Checks {Γ : List Ty} (w limit cursor : Nat) (stmt : Stmt SAM.signatures Γ .nat)
    (s : Complexity.Language.State Γ) : Prop :=
  ∀ t ctrl (e : Exec SAM.program stmt s t ctrl),
    ctrl.Satisfies (fun _ => True) (fun _ _ => True) t →
      ArenaReady e w limit 0 cursor cursor

namespace Checks

variable {Γ : List Ty} {w limit cursor : Nat} {s : Complexity.Language.State Γ}
    {τ : Ty} {v : Prim Γ τ} {buf : Atom Γ (.buffer .nat)} {k x : Atom Γ .nat}

theorem bind {tail : Stmt SAM.signatures (τ :: Γ) .nat}
    (fit : PrimFits w s.locals v)
    (rest : Checks w limit cursor tail (s.cons (v.eval s.locals))) :
    Checks w limit cursor (.letPrim v tail) s := by
  intro t ctrl e ok
  cases e with
  | letPrim body => exact .letPrim fit (rest _ _ body (by cases ctrl <;> exact ok))

theorem branch {c : Atom Γ .bool} {l r : Stmt SAM.signatures Γ .nat}
    (left : Checks w limit cursor l s) (right : Checks w limit cursor r s) :
    Checks w limit cursor (.ite c l r) s := by
  intro t ctrl e ok
  cases e with
  | iteTrue test body => exact .iteTrue (test := test) (left _ _ body ok)
  | iteFalse test body => exact .iteFalse (test := test) (right _ _ body ok)

theorem load {tail : Stmt SAM.signatures (.nat :: Γ) .nat}
    (fit : (buf.eval s.locals).length < 2^w)
    (rest : ∀ z : Nat, s.heap.read (buf.eval s.locals) (k.eval s.locals) = .ok z →
      z < 2^w ∧ Checks w limit cursor tail (s.cons (τ := .nat) z)) :
    Checks w limit cursor (.read buf k tail) s := by
  intro t ctrl e ok
  apply ArenaReady.read_then e ok fit ((e.read_index_lt_length ok).trans fit)
  intro z loaded _ ex success
  exact ⟨(rest z loaded).1, (rest z loaded).2 _ _ ex success⟩

theorem save {tail : Stmt SAM.signatures Γ .nat}
    (fit : (buf.eval s.locals).length < 2^w)
    (index : k.eval s.locals < 2^w) (value : x.eval s.locals < 2^w)
    (rest : ∀ h, Checks w limit cursor tail ⟨s.locals, h⟩) :
    Checks w limit cursor (.seq (.write buf k x) tail) s := by
  intro t ctrl e ok
  exact ArenaReady.write_then e ok fit index value (fun h _ ex => rest h _ _ ex ok)

theorem update {target : Var Γ τ} (fit : PrimFits w s.locals v) :
    Checks w limit cursor (.assign target v) s := by
  intro t ctrl e _
  cases e
  exact .assign _ _ _ fit

theorem finish (fit : x.eval s.locals < 2^w) : Checks w limit cursor (.ret x) s := by
  intro t ctrl e _
  cases e
  exact .ret _ _ fit

end Checks

end Complexity.Language.Examples.SuffixAutomaton

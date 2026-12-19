/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Examples.Language.SuffixAutomaton.Machine.Entry
import Complexity.Language.Verification.RankedLoop

/-! # One-step specializations of the source WP equivalences -/

namespace Complexity.Language.Examples.SuffixAutomaton

namespace SourceRound

variable {Γ : List Ty} {τ : Ty} {s : Complexity.Language.State Γ}
  {N : Complexity.Language.State Γ → Prop} {R : Nat → Complexity.Language.State Γ → Prop}
  {v : Prim Γ τ} {k x : Atom Γ .nat} {buf : Atom Γ (.buffer .nat)}
  {cond : Atom Γ .bool} {l r : Stmt SAM.signatures Γ .nat}

theorem step {tail : Stmt SAM.signatures (τ :: Γ) .nat}
    (rest : TotalWP SAM.program tail (fun t => N t.tail) (fun z t => R z t.tail)
      (s.cons (v.eval s.locals))) :
    TotalWP SAM.program (.letPrim v tail) N R s :=
  (TotalWP.letPrim_iff _ _).mpr rest

theorem yes (test : cond.eval s.locals = true) (rest : TotalWP SAM.program l N R s) :
    TotalWP SAM.program (.ite cond l r) N R s := by
  rw [TotalWP.ite_iff, if_pos test]
  exact rest

theorem no (test : ¬ cond.eval s.locals = true) (rest : TotalWP SAM.program r N R s) :
    TotalWP SAM.program (.ite cond l r) N R s := by
  rw [TotalWP.ite_iff, if_neg test]
  exact rest

theorem load {tail : Stmt SAM.signatures (.nat :: Γ) .nat} {z : Nat}
    (read : s.heap.read (buf.eval s.locals) (k.eval s.locals) = .ok z)
    (rest : TotalWP SAM.program tail (fun t => N t.tail) (fun y t => R y t.tail)
      (s.cons (τ := .nat) z)) : TotalWP SAM.program (.read buf k tail) N R s :=
  (TotalWP.read_iff _ _ _).mpr ⟨z, read, rest⟩

theorem save {h : Heap}
    (write : s.heap.write (buf.eval s.locals) (k.eval s.locals) (x.eval s.locals) = .ok h)
    (rest : TotalWP SAM.program l N R ⟨s.locals, h⟩) :
    TotalWP SAM.program (.seq (.write buf k x) l) N R s :=
  (TotalWP.seq_iff _ _).mpr ((TotalWP.write_iff _ _ _).mpr ⟨h, write, rest⟩)

theorem update {t : Var Γ τ} (done : N (s.set t (v.eval s.locals))) :
    TotalWP SAM.program (.assign (result := .nat) t v) N R s :=
  (TotalWP.assign_iff _ _).mpr done

theorem finish (done : R (x.eval s.locals) s) : TotalWP SAM.program (.ret x) N R s :=
  (TotalWP.ret_iff _).mpr done

theorem neTest {x y : Nat} (h : x ≠ y) : ¬ decide (x=y) = true :=
  fun e => h (of_decide_eq_true e)

end SourceRound

end Complexity.Language.Examples.SuffixAutomaton

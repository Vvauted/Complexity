/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Examples.Language.SuffixAutomaton.Machine.SourceRound

/-! # Source transitions with exact table observations -/

namespace Complexity.Language.Examples.SuffixAutomaton

open Ram.LanguageCompiler SAM.extend_loop1

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

abbrev Loc := Complexity.Language.State [.nat, .nat, .buffer .nat, .nat, .nat, .nat]

def pending (xs : Buffer .nat) (last f b : Nat) (out : Table) (next n : Nat)
    (s : Loc) : Prop :=
  ∃ a h p q i r, s = entry xs last f b p q h ∧ Seen xs f a h ∧
    Walk f b out next a p q i r ∧ n = i+r+(if q = 0 then 1 else 0)

def answer (xs : Buffer .nat) (out : Table) (next value : Nat) (s : Loc) : Prop :=
  value = next ∧ xs.Contents s.heap out

open SourceRound

theorem round {xs : Buffer .nat} {last f b next : Nat} {out : Table} {n : Nat}
    {s : Loc} (pos : 0 < f) (bit : b < 2) (active : pending xs last f b out next n s) :
    TotalWP SAM.program Body
      (fun t => ∃ k, pending xs last f b out next k t ∧ k < n)
      (answer xs out next) s := by
  obtain ⟨a, h, p, target, i, r, rfl, seen, walk, rfl⟩ := active
  have room := seen.room
  obtain ⟨hp, ht⟩ := walk.positions pos
  unfold Body
  refine step (no (neTest hp.ne) (step ?_))
  cases walk with
  | root result value =>
    obtain ⟨_, w, done⟩ := seen.store (4*f+1) 1 (by omega) (by omega)
    subst out next
    exact yes rfl (step (yes rfl (step (step (save w (step (finish ⟨rfl, done.contents⟩)))))))
  | @install a p i r positive _ missing tail =>
    obtain ⟨_, w, kept⟩ := seen.store (4*p+2+b) f (by omega) (by omega)
    refine yes rfl (step (no (neTest positive.ne') (step (step (step ?_)))))
    refine load (seen.read (4*p+2+b) (by omega)) (step (yes (decide_eq_true missing) ?_))
    refine step (step (load (seen.read (4*p+1) (by omega)) ?_))
    refine step (step (step (save w (update ?_))))
    exact ⟨i+r+1, ⟨_, _, link a p, 0, i, r, rfl, kept, tail, rfl⟩, by simp⟩
  | @direct a p q positive _ found qpos qlt tight result value =>
    obtain ⟨_, w, done⟩ := seen.store (4*f+1) q (by omega) (by omega)
    subst out next
    have loaded : h.read xs (4*p+2+b) = .ok q := by
      rw [← found]; exact seen.read (4*p+2+b) (by omega)
    refine yes rfl (step (no (neTest positive.ne') (step (step (step ?_)))))
    refine load loaded (step (no (neTest qpos.ne') ?_))
    refine step (load (seen.read (4*p) (by omega)) (step (load (seen.read (4*q) (by omega)) ?_)))
    exact step (step (yes (decide_eq_true tight)
      (step (step (save w (step (finish ⟨rfl, done.contents⟩)))))))
  | @split a p q r positive _ found qpos qlt gap grow tail =>
    obtain ⟨_, w₁, _, w₂, _, w₃, _, w₄, _, w₅, _, w₆, kept⟩ := seen.copy qlt grow
    have loaded : h.read xs (4*p+2+b) = .ok q := by
      rw [← found]; exact seen.read (4*p+2+b) (by omega)
    refine yes rfl (step (no (neTest positive.ne') (step (step (step ?_)))))
    refine load loaded (step (no (neTest qpos.ne') ?_))
    refine step (load (seen.read (4*p) (by omega)) (step (load (seen.read (4*q) (by omega)) ?_)))
    refine step (step (no (neTest gap) (step ?_)))
    refine step (step (load (seen.read (4*q+1) (by omega)) ?_))
    refine step (step (load (seen.read (4*q+2) (by omega)) ?_))
    refine step (step (load (seen.read (4*q+3) (by omega)) ?_))
    refine step (step (save w₁ (step (step (save w₂ ?_)))))
    refine step (step (save w₃ (step (step (save w₄ ?_)))))
    refine step (step (save w₅ (step (step (save w₆ (update ?_))))))
    exact ⟨r, ⟨_, _, p, q, 0, r, rfl, kept, tail, by simp [qpos.ne']⟩, by simp⟩
  | @redirect a p q r positive _ qpos _ found tail =>
    obtain ⟨_, w, kept⟩ := seen.store (4*p+2+b) (f+1) (by omega) (by omega)
    refine no (neTest qpos.ne') (step (no (neTest positive.ne') (step (step (step ?_)))))
    refine load (seen.read (4*p+2+b) (by omega)) (step (yes (decide_eq_true found) ?_))
    refine step (step (load (seen.read (4*p+1) (by omega)) ?_))
    refine step (step (step (step (save w (update ?_)))))
    exact ⟨r, ⟨_, _, link a p, target, 0, r, rfl, kept, tail, by simp [qpos.ne']⟩, by simp [qpos.ne']⟩
  | @done a p q _ qpos _ stop result value =>
    subst out next
    refine no (neTest qpos.ne') (step ?_)
    by_cases zero : p = 0
    · exact yes (decide_eq_true zero) (step (finish ⟨rfl, seen.contents⟩))
    · refine no (neTest zero) (step (step (step (load (seen.read (4*p+2+b) (by omega)) ?_))))
      exact step (no (neTest (stop.resolve_left zero)) (step (finish ⟨rfl, seen.contents⟩)))

end Complexity.Language.Examples.SuffixAutomaton

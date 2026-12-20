/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Examples.Language.SuffixAutomaton.Machine.Entry
import Complexity.Language.Verification.RankedLoop
import Complexity.Language.Verification.Path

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

theorem round {xs : Buffer .nat} {last f b next : Nat} {out : Table} {n : Nat}
    {s : Loc} (pos : 0 < f) (bit : b < 2) (active : pending xs last f b out next n s) :
    TotalWP SAM.program Body
      (fun t => ∃ k, pending xs last f b out next k t ∧ k < n)
      (answer xs out next) s := by
  obtain ⟨a, h, p, target, i, r, rfl, seen, walk, rfl⟩ := active
  have room := seen.room
  obtain ⟨hp, ht⟩ := walk.positions pos
  cases walk with
  | root result value =>
    obtain ⟨_, w, done⟩ := seen.store (4*f+1) 1 (by omega) (by omega)
    subst out next
    source_path
    exact ⟨rfl, done.contents⟩
  | @install a p i r positive _ missing tail =>
    obtain ⟨_, w, kept⟩ := seen.store (4*p+2+b) f (by omega) (by omega)
    source_path using [seen.read (4*p+2+b) (by omega), seen.read (4*p+1) (by omega)]
    exact ⟨i+r+1, ⟨_, _, link a p, 0, i, r, rfl, kept, tail, rfl⟩, by simp⟩
  | @direct a p q positive _ found qpos qlt tight result value =>
    obtain ⟨_, w, done⟩ := seen.store (4*f+1) q (by omega) (by omega)
    subst out next
    have loaded : h.read xs (4*p+2+b) = .ok q := by
      rw [← found]; exact seen.read (4*p+2+b) (by omega)
    source_path using [seen.read (4*p) (by omega), seen.read (4*q) (by omega)]
    exact ⟨rfl, done.contents⟩
  | @split a p q r positive _ found qpos qlt gap grow tail =>
    obtain ⟨_, w₁, _, w₂, _, w₃, _, w₄, _, w₅, _, w₆, kept⟩ := seen.copy qlt grow
    have loaded : h.read xs (4*p+2+b) = .ok q := by
      rw [← found]; exact seen.read (4*p+2+b) (by omega)
    source_path using [seen.read (4*p) (by omega), seen.read (4*q) (by omega),
      seen.read (4*q+1) (by omega), seen.read (4*q+2) (by omega),
      seen.read (4*q+3) (by omega)]
    exact ⟨r, ⟨_, _, p, q, 0, r, rfl, kept, tail, by simp [qpos.ne']⟩, by simp⟩
  | @redirect a p q r positive _ qpos _ found tail =>
    obtain ⟨_, w, kept⟩ := seen.store (4*p+2+b) (f+1) (by omega) (by omega)
    source_path using [seen.read (4*p+2+b) (by omega), seen.read (4*p+1) (by omega)]
    exact ⟨r, ⟨_, _, link a p, target, 0, r, rfl, kept, tail, by simp [qpos.ne']⟩, by simp [qpos.ne']⟩
  | @done a p q _ qpos _ stop result value =>
    subst out next
    by_cases zero : p = 0
    · source_path
      exact ⟨rfl, seen.contents⟩
    · source_path using [seen.read (4*p+2+b) (by omega), stop.resolve_left zero]
      exact ⟨rfl, seen.contents⟩

end Complexity.Language.Examples.SuffixAutomaton

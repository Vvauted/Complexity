/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Examples.Language.SuffixAutomaton.Machine.Round
import Complexity.Computability.Ram.Compiler.Language.Arena.Measured.Return

/-! # Unbudgeted termination and the source extension theorem -/

namespace Complexity.Language.Examples.SuffixAutomaton

open Ram.LanguageCompiler SAM.extend_loop1

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000


variable {a out : Table} {last f b next i r : Nat}

private theorem takeTrue {c : Bool} {x y : Prop} (test : c = true)
    (ok : x) : (if c then x else y) := by rwa [if_pos test]

/-- Initialization, then the two walks. No resource premise. -/
def certificate (xs : Buffer .nat) (ext : Extension a last f b out next i r) :
    RankedLoop SAM.program Guard Body Nat where
  invariant := fun n s => pending xs last f b out next n s ∨
    ∃ h, s = entry xs last f b f 0 h ∧ Seen xs f a h ∧ n = i+r+2
  active := fun n s => pending xs last f b out next n s ∨
    ∃ h, s = entry xs last f b f 0 h ∧ Seen xs f a h ∧ n = i+r+2
  rank := id
  normal := fun _ => False
  returned := answer xs out next
  test := by
    have pos := ext.positive.trans ext.old
    rintro n s (⟨a', h, p, q, u, v, rfl, hs, walk, rank⟩ | ⟨h, rfl, hs, rank⟩)
    · simp only [Guard, TotalWP.letPrim_iff, TotalWP.ret_iff]
      refine takeTrue (decide_eq_true pos) ?_
      exact .inl ⟨a', h, p, q, u, v, rfl, hs, walk, rank⟩
    · simp only [Guard, TotalWP.letPrim_iff, TotalWP.ret_iff]
      refine takeTrue (decide_eq_true pos) ?_
      exact .inr ⟨h, rfl, hs, rank⟩
  advance := by
    rintro n s (act | ⟨h, rfl, seen, rfl⟩)
    · refine (round (ext.positive.trans ext.old) ext.binary act).mono_post ?_ (fun _ _ v => v)
      rintro _ ⟨k, rest, smaller⟩
      exact ⟨k, .inl rest, smaller⟩
    · have old := ext.old
      obtain ⟨_, w, hs⟩ := seen.store (4*f) _ (by omega) ext.growth
      unfold Body
      refine SourceRound.step (SourceRound.yes (decide_eq_true (Eq.refl f)) ?_)
      refine SourceRound.step (SourceRound.load (seen.read (4*last) (by omega)) ?_)
      refine SourceRound.step (SourceRound.step (SourceRound.save w (SourceRound.update ?_)))
      exact ⟨i+r+1, .inl ⟨_, _, last, 0, i, r, rfl, hs, ext.walk, rfl⟩, Nat.lt_succ_self _⟩

theorem initial {xs : Buffer .nat} {h : Heap} (ext : Extension a last f b out next i r)
    (obs : xs.Contents h a) :
    (certificate xs ext).invariant (i+r+2) (entry xs last f b f 0 h) :=
  .inr ⟨h, rfl, ⟨obs, ext.capacity, ext.small⟩, rfl⟩

theorem extend_total (ext : Extension a last f b out next i r) :
    FunctionTotal SAM.program SAM.extendId
      (fun args h => args.head.Contents h a ∧ args.tail.head = last ∧
        args.tail.tail.head = f ∧ args.tail.tail.tail.head = b)
      (fun args _ value finish => value = next ∧ args.head.Contents finish out) := by
  ram_source_total_intro (xs l fresh bit)
  rintro h ⟨obs, rfl, rfl, rfl⟩
  change TotalWP _ SAM.extendBody _ _ _
  rw [SAM.extendBody, TotalWP.letPrim_iff, TotalWP.letPrim_iff, TotalWP.seq_iff]
  exact ((certificate xs ext).total (initial ext obs)).mono_post
    (fun _ bad => False.elim bad) (fun _ _ value => value)

end Complexity.Language.Examples.SuffixAutomaton

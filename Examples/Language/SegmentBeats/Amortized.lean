/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Examples.Language.SegmentBeats.Math.Potential
import Mathlib.Data.Nat.Log

/-! # Amortized visits for arbitrary interleavings of caps and sums

The logical state is indexed by position. The summaries sampled by the traversal
stand for the stored fields after pushing ancestral caps. Evaluating a Finset
specification is not an implementation of such a field read.
-/

namespace Complexity.Examples.SegmentBeats
open Finset

inductive Action
  | chmin (u : Cut)
  | sum (lo hi : Nat)

def Action.Valid : Action → Prop
  | .chmin u => 0 < u.cap
  | .sum _ _ => True

def Action.next (x : Nat → Nat) : Action → Nat → Nat
  | .chmin u => u.apply x
  | .sum _ _ => x

def Action.visits (x : Nat → Nat) (l h : Nat) : Action → Nat
  | .chmin u => (update x l h u).2
  | .sum lo hi => (query x l h lo hi).2

/-- Actual visits along the successive logical states. -/
def work (x : Nat → Nat) (l h : Nat) : List Action → Nat
  | [] => 0
  | a :: rest => a.visits x l h + work (a.next x) l h rest

theorem step_bound (x : Nat → Nat) (l h : Nat) (a : Action) (ok : a.Valid) :
    a.visits x l h + 2 * potential (a.next x) l h ≤ 1 + 8*h + 2 * potential x l h := by
  cases a with
  | chmin u =>
    have e := Nat.mul_le_mul_left (4*h) (edges_le l h u.lo u.hi)
    have pay := update_bound x l h u ok
    simp only [Action.visits, Action.next]
    omega
  | sum lo hi =>
    have e := Nat.mul_le_mul_left (4*h) (edges_le l h lo hi)
    have pay := query_bound x l h lo hi
    simp only [Action.visits, Action.next]
    omega

/-- Keep the final potential for composition across batches. -/
theorem telescope (x : Nat → Nat) (l h : Nat) (ops : List Action)
    (ok : ∀ a ∈ ops, a.Valid) :
    work x l h ops + 2 * potential (ops.foldl Action.next x) l h ≤
      ops.length * (1 + 8*h) + 2 * potential x l h := by
  induction ops generalizing x with
  | nil => simp [work]
  | cons a rest ih =>
    have pay := step_bound x l h a (ok a (by simp))
    have tail := ih (a.next x) (fun b hb => ok b (List.mem_cons_of_mem _ hb))
    rw [work, List.foldl_cons, List.length_cons, Nat.succ_mul rest.length (1 + 8*h)]
    omega

/-- Initial distinct counts cost at most one unit per leaf per level. -/
theorem amortized (x : Nat → Nat) (l h : Nat) (ops : List Action)
    (ok : ∀ a ∈ ops, a.Valid) :
    work x l h ops ≤ ops.length * (1 + 8*h) + 2 * (2^h * (h+1)) := by
  have t := telescope x l h ops ok
  have p := potential_le x l h
  omega

/-- Explicit O((n+q)(1+log n)), including n=1. -/
theorem visits_log (x : Nat → Nat) (l h n : Nat) (size : n = 2^h)
    (ops : List Action) (ok : ∀ a ∈ ops, a.Valid) :
    work x l h ops ≤ 8 * (n + ops.length) * (1 + Nat.log 2 n) := by
  subst n
  rw [Nat.log_pow (by decide : 1 < 2)]
  apply (amortized x l h ops ok).trans
  calc
    _ ≤ ops.length * (8 + 8*h) + 8 * (2^h * (h+1)) :=
      Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) (Nat.mul_le_mul_right _ (by decide))
    _ = _ := by ring

end Complexity.Examples.SegmentBeats

/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Examples.Language.SegmentBeats.Machine.CutBudget
import Examples.Language.SegmentBeats.Execution
import Complexity.Computability.Ram.Compiler.Language.LocalCalls

/-!
# Work and depth of a range update

`Visit.paired` uses the same visits and the same per-visit allowance as
`Visit.measured`. It supplies a conditional callee bound at the exact
entry for use with `chmin_total`. The measured proof supplies the separate
word, arena and readiness guarantees for execution.
-/

namespace Complexity.Language.Examples.SegmentBeats

open Ram.LanguageCompiler

/-- Uniform work and internal depth of the join. -/
def pullBudget := function_budget% Beats.program Beats.pullId

/-- The argument environment and heap of one invocation of `chmin`. -/
abbrev visitInput (t : Views) (p lo hi ql qr cap : Nat) (h : Heap) :=
  fun (args : Env Beats.signatures[Beats.chminId].params) (k : Heap) =>
    args = Beats.chmin_args t.mx t.snd t.cnt t.sm p lo hi ql qr cap ∧ k = h

/-- Pair the two conditional bounds at the same invocation. -/
abbrev visitBound (t : Views) (p lo hi ql qr cap : Nat) (h : Heap) (work depth : Nat) :=
  FunctionWorkDepth Beats.program Beats.chminId (visitInput t p lo hi ql qr cap h)
    (fun _ _ => work) (fun _ _ => depth)

variable {t : Views} {B ql qr cap p lo hi x a sl sr ls rs nl nr dl dr wl wr : Nat}
  {h h₁ h₂ h₃ h₄ f : Heap}

/-- One split with independently priced children. Each child starts on
the heap returned by the preceding call. -/
def splitBudget
    (mx : h.read t.mx p = .ok x) (snd : h.read t.snd p = .ok a)
    (_fx : x < B) (_fa : a < B) (act : action lo hi ql qr cap x a = 2)
    (_indices : p + p + 1 < B)
    (pushL : Lower t B (p+p) x h sl h₁)
    (pushR : Lower t B (p+p+1) x h₁ sr h₂)
    (left : Visit t B ql qr cap (p+p) lo (middle lo hi) h₂ ls h₃ nl dl)
    (right : Visit t B ql qr cap (p+p+1) (middle lo hi) hi h₃ rs h₄ nr dr)
    (join : Pull t B p (p+p) (p+p+1) ls rs h₄ f)
    (ihL : visitBound t (p+p) lo (middle lo hi) ql qr cap h₂ wl (dl+1))
    (ihR : visitBound t (p+p+1) (middle lo hi) hi ql qr cap h₃ wr (dr+1)) :
    FunctionBudgetOn Beats.program Beats.chminId (visitInput t p lo hi ql qr cap h) :=
  function_budget% Beats.program Beats.chminId on (visitInput t p lo hi ql qr cap h)
    +local using [routeBudget.property, lowerBudget.property, pullBudget.property,
      route_total lo hi ql qr cap x a h, lower_total pushL, lower_total pushR,
      chmin_total left, chmin_total right, pull_total join]

variable {s n d : Nat}

/-- Charge the return-flag initialization once at entry. The sibling
calls share their stack space and the leaf helpers use one extra frame. -/
theorem Visit.paired (run : Visit t B ql qr cap p lo hi h s f n d) :
    visitBound t p lo hi ql qr cap h (toll * n + 2) (d + 1) := by
  have routing := routeBudget.property
  have lowering := lowerBudget.property
  have pulling := pullBudget.property
  induction run with
  | @skip p lo hi h x a _ mx snd _ _ act _ _ =>
    ram_source_calls_intro
    ram_source_calls +local using [route_total lo hi ql qr cap x a h]
    all_goals ram_bound [toll, layer]
  | @cut p lo hi h x a s f mx snd fx fa act update =>
    ram_source_calls_intro
    ram_source_calls +local using [lower_total update, route_total lo hi ql qr cap x a h]
    all_goals ram_bound [toll, layer]
  | @split p lo hi h x a sl sr h₁ h₂ h₃ h₄ ls rs f nl nr dl dr mx snd fx fa act
      indices pushL pushR left right join ihL ihR =>
    ram_source_calls_intro
    ram_source_calls +local using [route_total lo hi ql qr cap x a h,
      lower_total pushL, lower_total pushR, chmin_total left, chmin_total right, pull_total join]
    all_goals ram_bound [toll, layer]

-- These checks concern weakening the inferred certificate and composing
-- the actual calls. The inferred work need not be tight on every input.
variable (mx : h.read t.mx p = .ok x) (snd : h.read t.snd p = .ok a)
    (fx : x < B) (fa : a < B) (act : action lo hi ql qr cap x a = 2)
    (indices : p + p + 1 < B)
    (pushL : Lower t B (p+p) x h sl h₁)
    (pushR : Lower t B (p+p+1) x h₁ sr h₂)
    (left : Visit t B ql qr cap (p+p) lo (middle lo hi) h₂ ls h₃ nl dl)
    (right : Visit t B ql qr cap (p+p+1) (middle lo hi) hi h₃ rs h₄ nr dr)
    (join : Pull t B p (p+p) (p+p+1) ls rs h₄ f)
    (ihL : visitBound t (p+p) lo (middle lo hi) ql qr cap h₂ wl (dl+1))
    (ihR : visitBound t (p+p+1) (middle lo hi) hi ql qr cap h₃ wr (dr+1))

example :
    let step := splitBudget mx snd fx fa act indices pushL pushR left right join ihL ihR
    ¬ (step.work ≤ step.work - 1) ∧ ¬ (step.depth ≤ max dl dr + 1) ∧
      visitBound t p lo hi ql qr cap h step.work step.depth := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · simp only [splitBudget]
    omega
  · simp only [splitBudget]
    omega
  ram_source_calls_intro
  have route := route_total lo hi ql qr cap x a h
  have first := lower_total pushL
  have second := lower_total pushR
  have lhs := chmin_total left
  have rhs := chmin_total right
  have finish := pull_total join
  have resultOnly := lhs.consequence (post' := fun _ _ result _ => result = ls)
    (fun _ _ pre => pre) (fun _ _ _ _ _ post => post.1)
  -- Swapping just the child resource contracts changes their required inputs.
  fail_if_success (solve | ram_source_calls using [
    (routeBudget.property, route), (lowerBudget.property, first), (lowerBudget.property, second),
    (ihR, lhs), (ihL, rhs), (pullBudget.property, finish)] <;> exact Nat.le_refl _)
  -- The join needs the left result. The right call also needs the left output heap.
  fail_if_success (solve | ram_source_calls using [
    (routeBudget.property, route), (lowerBudget.property, first), (lowerBudget.property, second),
    (ihL, resultOnly), (ihR, rhs), (pullBudget.property, finish)] <;> exact Nat.le_refl _)
  -- The second push must run before the first recursive call.
  fail_if_success ram_source_calls using [
    (routeBudget.property, route), (lowerBudget.property, first),
    (ihL, lhs), (ihR, rhs), (pullBudget.property, finish)]
  ram_source_calls using [
    (routeBudget.property, route), (lowerBudget.property, first), (lowerBudget.property, second),
    (ihL, lhs), (ihR, rhs), (pullBudget.property, finish)]
  all_goals exact Nat.le_refl _

-- Local selection checks each entry before consuming a contract.
example :
    let step := splitBudget mx snd fx fa act indices pushL pushR left right join ihL ihR
    visitBound t p lo hi ql qr cap h step.work step.depth := by
  dsimp only
  ram_source_calls_intro
  have routing := routeBudget.property
  have lowering := lowerBudget.property
  have pulling := pullBudget.property
  have route := route_total lo hi ql qr cap x a h
  have first := lower_total pushL
  have rhs := chmin_total right
  have finish := pull_total join
  have lhs := chmin_total left
  -- The first push cannot stand in for the second at its new entry.
  fail_if_success ram_source_calls +local
  have second := lower_total pushR
  ram_source_calls +local
  all_goals exact Nat.le_refl _

example :
    let step := splitBudget mx snd fx fa act indices pushL pushR left right join ihL ihR
    visitBound t p lo hi ql qr cap h step.work step.depth := by
  have resultOnly := (chmin_total left).consequence (post' := fun _ _ result _ => result = ls)
    (fun _ _ pre => pre) (fun _ _ _ _ _ post => post.1)
  -- The right child needs the heap returned by the left child.
  fail_if_success
    ram_source_calls_intro
    ram_source_calls +local using [routeBudget.property, lowerBudget.property, pullBudget.property,
      route_total lo hi ql qr cap x a h, lower_total pushL, lower_total pushR,
      chmin_total right, pull_total join]
  exact (splitBudget mx snd fx fa act indices pushL pushR left right join ihL ihR).property

example :
    let step := splitBudget mx snd fx fa act indices pushL pushR left right join ihL ihR
    visitBound t p lo hi ql qr cap h step.work step.depth := by
  have resultOnly := (chmin_total left).consequence (post' := fun _ _ result _ => result = ls)
    (fun _ _ pre => pre) (fun _ _ _ _ _ post => post.1)
  -- Both left contracts apply at the same entry.
  fail_if_success
    ram_source_calls_intro
    ram_source_calls +local using [routeBudget.property, lowerBudget.property, pullBudget.property,
      route_total lo hi ql qr cap x a h, lower_total pushL, lower_total pushR,
      chmin_total left, chmin_total right, pull_total join]
  exact (splitBudget mx snd fx fa act indices pushL pushR left right join ihL ihR).property

end Complexity.Language.Examples.SegmentBeats

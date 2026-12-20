/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Examples.Language.SegmentBeats.Machine.Source
import Complexity.Computability.Ram.Compiler.Language.CallBudget

/-!
# Work and depth of a range cut

The two reads and the routing contract select a path through the recursive
program. The bounds are conditional on realization. The measured layer
separately establishes readiness under word and arena hypotheses.
-/

namespace Complexity.Language.Examples.SegmentBeats

open Ram.LanguageCompiler

/-- Uniform helper bounds for the router. -/
def routeBudget := function_budget% Beats.program Beats.routeId

/-- Uniform helper bounds for the two-store update. -/
def lowerBudget := function_budget% Beats.program Beats.lowerId

variable {t : Views} {B ql qr cap p lo hi x a s : Nat} {h f : Heap}

/-- Price the exact input of a cut. The router's result selects the update
and its heap equality justifies the input of the second call. The data
bounds retain the domain of `Visit.cut` for the source proof below. -/
def cutBudget (mx : h.read t.mx p = .ok x) (snd : h.read t.snd p = .ok a)
    (_fx : x < B) (_fa : a < B) (act : action lo hi ql qr cap x a = 1)
    (update : Lower t B p cap h s f) :
    FunctionBudgetOn Beats.program Beats.chminId
      (fun args k => args = Beats.chmin_args t.mx t.snd t.cnt t.sm p lo hi ql qr cap ∧ k = h) := by
  exact function_budget% Beats.program Beats.chminId on
    (fun args k => args = Beats.chmin_args t.mx t.snd t.cnt t.sm p lo hi ql qr cap ∧ k = h)
    using [(routeBudget.property, route_total lo hi ql qr cap x a h),
      (lowerBudget.property, lower_total update)]

/-- The two calls reuse one internal frame. -/
theorem cutBudget_depth (mx : h.read t.mx p = .ok x) (snd : h.read t.snd p = .ok a)
    (fx : x < B) (fa : a < B) (act : action lo hi ql qr cap x a = 1)
    (update : Lower t B p cap h s f) :
    (cutBudget mx snd fx fa act update).depth = 1 := rfl

-- The same cut witnesses give totality independently of the inferred prices.
example (mx : h.read t.mx p = .ok x) (snd : h.read t.snd p = .ok a)
    (fx : x < B) (fa : a < B) (act : action lo hi ql qr cap x a = 1)
    (update : Lower t B p cap h s f) :
    let budget := cutBudget mx snd fx fa act update
    let input := fun (args : Env Beats.signatures[Beats.chminId].params) (k : Heap) =>
      args = Beats.chmin_args t.mx t.snd t.cnt t.sm p lo hi ql qr cap ∧ k = h
    FunctionTotal Beats.program Beats.chminId input
      (fun _ _ value finish => value = s ∧ finish = f) ∧
    FunctionWorkDepth Beats.program Beats.chminId input (fun _ _ => budget.work)
      (fun _ _ => 1) :=
  ⟨chmin_total (Visit.cut mx snd fx fa act update), (cutBudget mx snd fx fa act update).property⟩

-- Each attempted budget has the same entry and the same reached calls.
example (mx : h.read t.mx p = .ok x) (snd : h.read t.snd p = .ok a)
    (fx : x < B) (fa : a < B) (act : action lo hi ql qr cap x a = 1)
    (update : Lower t B p cap h s f) :
    FunctionWorkDepth Beats.program Beats.chminId
      (fun args k => args = Beats.chmin_args t.mx t.snd t.cnt t.sm p lo hi ql qr cap ∧ k = h)
      (fun _ _ => (cutBudget mx snd fx fa act update).work) (fun _ _ => 1) := by
  ram_source_calls_intro
  have route := route_total lo hi ql qr cap x a h
  have lower := lower_total update
  have heapOnly := route.consequence (post' := fun _ _ _ k => k = h)
    (fun _ _ proof => proof) (fun _ _ _ _ _ post => post.2)
  have tagOnly := route.consequence
    (post' := fun _ _ tag _ => tag = action lo hi ql qr cap x a)
    (fun _ _ proof => proof) (fun _ _ _ _ _ post => post.1)
  -- Without the cut equation the route expression has no known tag.
  fail_if_success
    clear act
    ram_source_calls using [(routeBudget.property, route), (lowerBudget.property, lower)]
  -- Neither projection alone suffices.
  fail_if_success ram_source_calls using
    [(routeBudget.property, heapOnly), (lowerBudget.property, lower)]
  fail_if_success (solve | ram_source_calls using
    [(routeBudget.property, tagOnly), (lowerBudget.property, lower)] <;> exact Nat.le_refl _)
  -- Neither omitting the update nor supplying the router again prices it.
  fail_if_success (solve | ram_source_calls using
    [(routeBudget.property, route)] <;> exact Nat.le_refl _)
  fail_if_success ram_source_calls using
    [(routeBudget.property, route), (routeBudget.property, route)]
  ram_source_calls using [(routeBudget.property, route), (lowerBudget.property, lower)]
  all_goals exact Nat.le_refl _

end Complexity.Language.Examples.SegmentBeats

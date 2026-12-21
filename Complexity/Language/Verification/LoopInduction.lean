/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Language.Verification.PathControl

/-!
# Invariants for finite source loops

At a generated loop boundary, prove preservation once for a true guard
and a normal body. Both the preservation step and the final observation
retain the call hypotheses at the exact states reached by the execution.
-/

namespace Complexity.Language

variable {signatures : List Signature} {Γ : List Ty} {result : Ty}

namespace LoopInvariant

variable (pg : Program signatures)
    (P : ∀ fn : Fin signatures.length,
      Env signatures[fn].params → Heap → Value signatures[fn].result → Heap → Prop)
    (guard : Stmt signatures Γ .bool) (body : Stmt signatures Γ result)
    (I : State Γ → Prop)

/-- A normal round preserves the invariant at the next guard entry. -/
abbrev Step : Prop :=
  ∀ current check next, I current →
    PathEvidence pg P guard (fun _ => False) (fun b s => b = true ∧ s = check) current →
    PathEvidence pg P body (fun s => s = next) (fun _ _ => False) check →
    I next

/-- The final observation of a successful loop. A fault gives no conclusion. -/
abbrev Exit (finish : State Γ) (control : Control result) : Prop :=
  match control with
  | .normal =>
    ∃ last, I last ∧
      PathEvidence pg P guard (fun _ => False) (fun b s => b = false ∧ s = finish) last
  | .returned value =>
    ∃ last check, I last ∧
      PathEvidence pg P guard (fun _ => False) (fun b s => b = true ∧ s = check) last ∧
      PathEvidence pg P body (fun _ => False) (fun v s => v = value ∧ s = finish) check
  | .fault _ => True

end LoopInvariant

variable {pg : Program signatures}
    {P : ∀ fn : Fin signatures.length,
      Env signatures[fn].params → Heap → Value signatures[fn].result → Heap → Prop}
    {guard : Stmt signatures Γ .bool} {body : Stmt signatures Γ result}
    {entry finish : State Γ} {control : Control result} {I : State Γ → Prop}

/-- Carry an invariant along any prefix of normally completed iterations. -/
theorem Along.loop_head (reached : Along pg P (.while guard body) entry)
    (init : I entry) (step : LoopInvariant.Step pg P guard body I)
    {current : State Γ}
    (path : Relation.ReflTransGen (LoopStep pg guard body) entry current) : I current := by
  induction path with
  | refl => exact init
  | tail before round ih =>
    obtain ⟨check, test, iteration⟩ := round
    obtain ⟨tests, bodies⟩ := reached _ before
    exact step _ check _ ih ⟨⟨_, _, test, rfl, rfl⟩, tests⟩
      ⟨⟨_, _, iteration, rfl⟩, bodies check test⟩

private theorem Exec.loop_exit {stmt : Stmt signatures Γ result}
    (run : Exec pg stmt entry finish control) :
    ∀ (g : Stmt signatures Γ .bool) (b : Stmt signatures Γ result), stmt = .while g b →
      ∀ (start : State Γ) (inv : State Γ → Prop),
        Along pg P (.while g b) start →
        (∀ current, Relation.ReflTransGen (LoopStep pg g b) start current → inv current) →
        Relation.ReflTransGen (LoopStep pg g b) start entry →
        LoopInvariant.Exit pg P g b inv finish control := by
  induction run with
  | whileTrue test iteration _ _ _ ih =>
    intro g b eq start inv reached holds before
    cases eq
    exact ih _ _ rfl start inv reached holds (before.tail ⟨_, test, iteration⟩)
  | whileFalse test _ =>
    intro g b eq start inv reached holds before
    cases eq
    exact ⟨_, holds _ before, ⟨_, _, test, rfl, rfl⟩, (reached _ before).1⟩
  | whileReturn test iteration _ _ =>
    intro g b eq start inv reached holds before
    cases eq
    obtain ⟨tests, bodies⟩ := reached _ before
    exact ⟨_, _, holds _ before, ⟨⟨_, _, test, rfl, rfl⟩, tests⟩,
      ⟨_, _, iteration, rfl, rfl⟩, bodies _ test⟩
  | whileFault | whileGuardFault | whileGuardMissingReturn =>
    intro g b eq _ _ _ _ _
    exact True.intro
  | _ => intro g b eq; cases eq

/-- Use one preservation proof for either successful exit mode. -/
theorem Exec.loop_invariant (run : Exec pg (.while guard body) entry finish control)
    (reached : Along pg P (.while guard body) entry)
    (init : I entry) (step : LoopInvariant.Step pg P guard body I) :
    LoopInvariant.Exit pg P guard body I finish control :=
  run.loop_exit guard body rfl entry I reached
    (fun _ before => reached.loop_head init step before) .refl

/-- A normal loop ends at the actual output of its final false guard. -/
theorem Exec.loop_normal (run : Exec pg (.while guard body) entry finish .normal)
    (reached : Along pg P (.while guard body) entry)
    (init : I entry) (step : LoopInvariant.Step pg P guard body I) :
    ∃ last, I last ∧
      PathEvidence pg P guard (fun _ => False) (fun b s => b = false ∧ s = finish) last :=
  run.loop_invariant reached init step

/-- A return ends the loop at the returning body, without another guard. -/
theorem Exec.loop_returned {value : Value result}
    (run : Exec pg (.while guard body) entry finish (.returned value))
    (reached : Along pg P (.while guard body) entry)
    (init : I entry) (step : LoopInvariant.Step pg P guard body I) :
    ∃ last check, I last ∧
      PathEvidence pg P guard (fun _ => False) (fun b s => b = true ∧ s = check) last ∧
      PathEvidence pg P body (fun _ => False) (fun v s => v = value ∧ s = finish) check :=
  run.loop_invariant reached init step

end Complexity.Language

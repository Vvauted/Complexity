/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Computability.Ram.Compiler.Language.Arena.Realization
import Complexity.Computability.Ram.Compiler.Language.DepthBound

/-!
# Call depth from arena readiness

The source entry determines the reached calls. Arena readiness bounds their
nesting, while an independently supplied realization provides its own word
and heap evidence at its original width.
-/

namespace Ram.LanguageCompiler

open Complexity.Language

/-- Reconstruct any existing realization from this entry at the arena depth.
The realized execution keeps its width, final state and control. -/
theorem ArenaReady.depthBound {signatures : List Signature}
    {program : Complexity.Language.Program signatures}
    {Γ : List Ty} {result : Ty} {stmt : Complexity.Language.Stmt signatures Γ result}
    {entry finish : Complexity.Language.State Γ} {control : Control result}
    {execution : Complexity.Language.Exec program stmt entry finish control}
    {w heapLimit depth cursor last : Nat}
    (ready : ArenaReady execution w heapLimit depth cursor last) :
    StmtDepthBound program stmt entry depth := by
  induction ready with
  | skip entry => exact StmtDepthBound.mono (StmtDepthBound.skip entry) (Nat.zero_le _)
  | assign target value entry _ =>
      exact StmtDepthBound.mono (StmtDepthBound.assign target value entry) (Nat.zero_le _)
  | letPrim _ _ ih => exact StmtDepthBound.letPrim _ ih
  | @read Γ result kind w heapLimit depth cursor last buffer index continuation
      entry finish control value loaded body _ _ _ _ ih =>
      apply StmtDepthBound.read_of_success
      intro value actual
      cases Except.ok.inj (loaded.symm.trans actual)
      exact ih
  | @readNode Γ result kind w heapLimit depth cursor last ref continuation
      entry finish control head tail found body _ _ ih =>
      apply StmtDepthBound.readNode_of_success
      intro head tail actual
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (found.symm.trans actual))
      exact ih
  | write => exact StmtDepthBound.mono (StmtDepthBound.write _ _ _ _) (Nat.zero_le _)
  | @slice Γ result kind w heapLimit depth cursor last buffer offset length continuation
      entry finish control view sliced body _ _ _ _ _ ih =>
      refine StmtDepthBound.slice (nextBound := fun _ => depth) ?_ (fun _ _ => Nat.le_refl _)
      intro view actual
      cases Except.ok.inj (sliced.symm.trans actual)
      exact ih
  | alloc | consNode | scope =>
      intro _ _ _ _ realized
      cases realized
  | @seqNormal Γ result w heapLimit depth cursor middleCursor last first second
      entry middle finish control head tail _ _ ihHead ihTail =>
      intro _ _ _ _ realized
      cases realized with
      | seqNormal first second =>
          obtain ⟨rfl, _⟩ := head.deterministic first.erase
          exact .seqNormal (ihHead first) (ihTail second)
      | seqReturn first => cases (head.deterministic first.erase).2
  | @seqReturn Γ result w heapLimit depth cursor last first second entry finish value head _ ih =>
      intro _ _ _ _ realized
      cases realized with
      | seqNormal first _ => cases (head.deterministic first.erase).2
      | seqReturn first => exact .seqReturn (ih first)
  | iteTrue _ ih => exact StmtDepthBound.ite_true (by assumption) ih
  | iteFalse _ ih => exact StmtDepthBound.ite_false (by assumption) ih
  | matchNone _ ih => exact StmtDepthBound.match_none (by assumption) ih
  | matchSome _ _ ih => exact StmtDepthBound.match_some (by assumption) ih
  | @whileFalse Γ result w heapLimit depth cursor last guard body entry finish test _ ih =>
      intro _ _ _ _ realized
      cases realized with
      | whileFalse guard => exact .whileFalse (ih guard)
      | whileTrue guard _ _ | whileReturn guard _ =>
          cases Control.returned.inj (test.deterministic guard.erase).2
  | @whileTrue Γ result w heapLimit depth cursor guardCursor bodyCursor last guard body
      entry afterGuard afterBody finish control test iteration rest _ _ _ ihTest ihBody ihRest =>
      intro _ _ _ _ realized
      cases realized with
      | whileFalse guard => cases Control.returned.inj (test.deterministic guard.erase).2
      | whileTrue guard body rest =>
          obtain ⟨rfl, _⟩ := test.deterministic guard.erase
          obtain ⟨rfl, _⟩ := iteration.deterministic body.erase
          exact .whileTrue (ihTest guard) (ihBody body) (ihRest rest)
      | whileReturn guard body =>
          obtain ⟨rfl, _⟩ := test.deterministic guard.erase
          cases (iteration.deterministic body.erase).2
  | @whileReturn Γ result w heapLimit depth cursor guardCursor last guard body
      entry afterGuard finish value test iteration _ _ ihTest ihBody =>
      intro _ _ _ _ realized
      cases realized with
      | whileFalse guard => cases Control.returned.inj (test.deterministic guard.erase).2
      | whileTrue guard body _ =>
          obtain ⟨rfl, _⟩ := test.deterministic guard.erase
          cases (iteration.deterministic body.erase).2
      | whileReturn guard body =>
          obtain ⟨rfl, _⟩ := test.deterministic guard.erase
          exact .whileReturn (ihTest guard) (ihBody body)
  | ret value entry _ => exact StmtDepthBound.mono (StmtDepthBound.ret value entry) (Nat.zero_le _)
  | @callReturn Γ result w heapLimit depth cursor calleeCursor last fn args continuation
      entry calleeFinish value finish control callee body _ _ _ ihCallee ihBody =>
      intro _ _ _ _ realized
      cases realized with
      | callReturn fits called body =>
          obtain ⟨rfl, controlEq⟩ := callee.deterministic called.erase
          cases Control.returned.inj controlEq
          exact .callReturn fits (ihCallee called) (ihBody body)

end Ram.LanguageCompiler

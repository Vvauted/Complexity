/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Language.Heap.Frame

/-!
# Heap changes with a conserved observation

The observation determines the allowed cells across successive changes.
The initial representation and any execution evidence are separate premises.
-/

namespace Complexity.Language.Heap

/-- A represented result with a conserved observation and a frame at the initial model. -/
structure Change {α β : Type} (rep : Heap → α → Prop) (observe : α → β)
    (cells : β → Set (Nat × Nat)) (initial : Heap) (before : α)
    (finish : Heap) (after : α) : Prop where
  represented : rep finish after
  same : observe after = observe before
  frame : PreservesOutside (cells (observe before)) initial finish

namespace Change

variable {α β : Type} {rep : Heap → α → Prop} {observe : α → β}
  {cells : β → Set (Nat × Nat)} {initial middle finish : Heap} {before current after : α}

/-- An unchanged represented model satisfies its frame. -/
theorem refl (represented : rep initial before) :
    Change rep observe cells initial before initial before :=
  ⟨represented, rfl, PreservesOutside.refl _ _⟩

/-- Compose through the same intermediate heap and model. -/
theorem trans (change : Change rep observe cells initial before middle current)
    (next : Change rep observe cells middle current finish after) :
    Change rep observe cells initial before finish after :=
  ⟨next.represented, next.same.trans change.same, change.frame.trans (change.same ▸ next.frame)⟩

/-- Transport a predicate of the conserved observation. -/
theorem preserve (change : Change rep observe cells initial before finish after)
    (P : β → Prop) (h : P (observe before)) : P (observe after) :=
  change.same.symm ▸ h

end Change
end Complexity.Language.Heap

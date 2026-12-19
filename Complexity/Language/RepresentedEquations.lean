/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Language.RepresentedFunction

/-!
# Ordinary equations for represented functions

Keep the mathematical source equation independent of machine bounds.
An optional value can be read back directly when its payload uses the
identity encoding. Heap-dependent payloads retain their own relation.
-/

universe u v

namespace Complexity.Language.RepresentedFunction

/-- An ordinary output equation identifies the witness of a total contract.
The source precondition, argument relation and final heap stay unchanged. -/
theorem Total.toRefines {α : Type u} {β : α → Type v} {signatures : List Signature}
    {program : Program signatures} {fn : Fin signatures.length}
    {representation : FunctionRepresentation α β signatures[fn]}
    {pre : α → Prop} {f : (x : α) → β x}
    (spec : Total program fn representation pre (fun x y => y = f x)) :
    Refines program fn representation pre f := by
  intro x valid
  apply (spec x valid).consequence (fun _ _ represented => represented)
  rintro args initial value finish _ ⟨_, represented, rfl⟩
  exact represented

end Complexity.Language.RepresentedFunction

namespace Complexity.Language.Representation

/-- An optional identity encoding has exactly the selected payload.
In particular no value needs to be read for the absent case. -/
theorem option_refl_iff {τ : Ty} {x y : Option (Value τ)} {heap : Heap} :
    (ofEmbedding (Function.Embedding.refl (Value τ))).option.Rel x y heap ↔ y = x := by
  cases x <;> cases y <;> simp [option, ofEmbedding, eq_comm]

end Complexity.Language.Representation

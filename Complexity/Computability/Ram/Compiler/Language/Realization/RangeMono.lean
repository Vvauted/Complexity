import Complexity.Computability.Ram.Compiler.Language.Realization.Coverage

/-!
# Widening a static range certificate

Only literal bounds depend on the word width. A wider machine can reuse the
same set of covered functions and the same proofs of call closure.
-/

namespace Ram.LanguageCompiler

open Complexity.Language

variable {w v : Nat} {Γ : List Ty} {τ : Ty} {signatures : List Signature}

/-- Every fitting literal fits at any larger width. -/
theorem AtomBounded.mono {atom : Atom Γ τ} (h : AtomBounded w atom) (le : w ≤ v) :
    AtomBounded v atom := by
  have limit : 2 ^ w ≤ (2 : Nat) ^ v := Nat.pow_le_pow_right (by decide) le
  cases atom with
  | var _ | unit => exact h
  | nat _ | bool _ => exact Nat.lt_of_lt_of_le h limit

/-- Widen the operand bounds of a supported primitive. -/
theorem PrimBounded.mono {prim : Prim Γ τ} (h : PrimBounded w prim) (le : w ≤ v) :
    PrimBounded v prim := by
  cases prim <;> first
    | exact h
    | exact AtomBounded.mono h le
    | exact ⟨h.1.mono le, h.2.mono le⟩

/-- Widen each actual argument of a call. -/
theorem ArgsBounded.mono {params : List Ty} {args : Args Γ params}
    (h : ArgsBounded w args) (le : w ≤ v) : ArgsBounded v args := by
  induction args with
  | nil => exact h
  | cons _ _ ih => exact ⟨h.1.mono le, ih h.2⟩

/-- Widen the static checks throughout a statement, including call continuations. -/
theorem RangePreserving.mono {stmt : Complexity.Language.Stmt signatures Γ τ}
    (h : RangePreserving w stmt) (le : w ≤ v) : RangePreserving v stmt := by
  induction stmt with
  | skip => exact h
  | assign _ _ => exact PrimBounded.mono h le
  | letPrim _ _ ih | call _ _ _ ih => exact ⟨h.1.mono le, ih h.2⟩
  | read _ _ _ ih => exact ⟨h.1.mono le, h.2.1.mono le, ih h.2.2⟩
  | write _ _ _ => exact ⟨h.1.mono le, h.2.1.mono le, h.2.2.mono le⟩
  | seq _ _ fst snd => exact ⟨fst h.1, snd h.2⟩
  | ite _ _ _ left right | matchOption _ _ _ left right =>
      exact ⟨h.1.mono le, left h.2.1, right h.2.2⟩
  | ret _ => exact AtomBounded.mono h le
  | readNode | consNode | slice | alloc | scope | «while» => exact h

/-- Reuse the original call-closed cover at any width at least as large as the checked width. -/
theorem RangeClosedAt.mono {program : Complexity.Language.Program signatures}
    {fn : Fin signatures.length} (h : RangeClosedAt w program fn) (le : w ≤ v) :
    RangeClosedAt v program fn := by
  obtain ⟨included, entry, closed⟩ := h
  refine ⟨included, entry, fun i hi => ?_⟩
  obtain ⟨body, calls⟩ := closed i hi
  exact ⟨body.mono le, calls⟩

end Ram.LanguageCompiler

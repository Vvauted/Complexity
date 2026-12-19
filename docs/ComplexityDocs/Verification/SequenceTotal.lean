/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Computability.Ram.Compiler.Language.Arena.Measured.AccessTotal
import Complexity.Computability.Ram.Compiler.Language.Arena.Measured.SequenceTotal

/-!
# Resume after a separately measured prefix

Use `ArenaMeasured.seq_measured_of_total total head` when the source proof
covers the sequence and the resource proof covers its first statement.
Here the prefix may allocate or change locals. Its contract fixes the exit
cursor and bounds its cost. Only normal exits need word bounds for the read.

The source proof supplies the successful lookup at the actual middle heap
and the final result on either path. No separate index proof is needed.
-/

namespace ComplexityDocs.Verification.SequenceTotal

open Complexity.Language Ram.LanguageCompiler

variable {signatures : List Signature} {program : Program signatures}
    {Γ : List Ty} {entry : State Γ} {w limit depth cursor : Nat}
    {normal : State Γ → Prop} {returned : Value .nat → State Γ → Prop}

example {first : Stmt signatures Γ .nat} {xs : Atom Γ (.buffer .nat)} {i : Atom Γ .nat}
    {stop budget : Nat}
    (total : TotalWP program (.seq first (.read xs i (.ret (.var .here)))) normal returned entry)
    (head : ArenaMeasured program w limit depth first
      (fun middle control pos steps => pos = stop ∧ steps ≤ budget ∧
        (control = .normal →
          (xs.eval middle.locals).length < 2 ^ w ∧
          ∀ n, middle.heap.read (xs.eval middle.locals) (i.eval middle.locals) = .ok n →
            n < 2 ^ w)) entry cursor) :
    ArenaMeasured program w limit depth (.seq first (.read xs i (.ret (.var .here))))
      (fun finish control pos steps => control.Satisfies normal returned finish ∧
        pos = stop ∧ steps ≤ budget + 2 + (readCodeSize + 4)) entry cursor := by
  refine ArenaMeasured.seq_measured_of_total total head ?_ ?_
  · rintro middle pos steps ⟨position, bound, ranges⟩ suffix
    obtain ⟨len, cells⟩ := ranges rfl
    refine ArenaMeasured.read_of_total suffix len cells ?_
    intro n _ fits result
    apply ArenaMeasured.ret fits
    exact ⟨(TotalWP.ret_iff _).mp result, position,
      Nat.add_le_add_right (Nat.add_le_add_right bound 2) _⟩
  · rintro middle value pos steps ⟨position, bound, _⟩ result
    exact ⟨result, position, by omega⟩

/-!
## When does an oversized return value matter?

Returning the first word skips the second return entirely. Even an
unrepresentable second word leaves the exact count at seven.
-/

variable {x y : Atom Γ .nat}

example (fits : x.eval entry.locals < 2 ^ w)
    (total : TotalWP program (.seq (.ret x) (.ret y)) normal returned entry) :
    ArenaMeasured program w limit depth (.seq (.ret x) (.ret y))
      (fun finish control pos steps =>
        control.Satisfies normal returned finish ∧ pos = cursor ∧ steps = 7) entry cursor := by
  have head : ArenaMeasured program w limit depth (.ret x)
      (fun _ control pos steps => control ≠ .normal ∧ pos = cursor ∧ steps = 4) entry cursor :=
    .ret fits ⟨by simp, rfl, rfl⟩
  refine ArenaMeasured.seq_measured_of_total total head ?_ ?_
  · intro _ _ _ observed _
    exact False.elim (observed.1 rfl)
  · rintro _ _ _ _ ⟨_, position, rfl⟩ result
    exact ⟨result, position, rfl⟩

/-- With a normal prefix, source totality and a measured prefix alone cannot
justify returning the oversized word, even with a trivial resource post. -/
example (large : 2 ^ w ≤ y.eval entry.locals) :
    TotalWP program (.seq .skip (.ret y)) (fun _ => True) (fun _ _ => True) entry ∧
    ArenaMeasured program w limit depth (result := .nat) .skip
      (fun _ _ _ _ => True) entry cursor ∧
    ¬ ArenaMeasured program w limit depth (.seq .skip (.ret y))
      (fun _ _ _ _ => True) entry cursor := by
  refine ⟨by simp, .skip trivial, ?_⟩
  intro measured
  obtain ⟨_, _, ready, _⟩ := measured.at_exec (.seqNormal (.skip entry) (.ret y entry))
  cases ready with
  | seqNormal _ suffix =>
    cases suffix with
    | ret _ _ fits => exact Nat.not_lt_of_le large fits
  | seqReturn head => cases head

end ComplexityDocs.Verification.SequenceTotal

/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Computability.Ram.Compiler.Language.Arena.Completion

/-!
# Reuse a returned value in an arena proof

[Loop contracts](ComplexityDocs/Verification/Loops.html) ·
[Space](ComplexityDocs/Verification/Space.html)

A local `do` block saves its result in an optional local. After the block
finishes, the generated code inspects that local. Use `ArenaReady.localReturn`
when the enclosing function returns the saved result. Use `ArenaReady.commit`
when a nested block forwards it to an enclosing slot. Both rules consume an
existing successful source execution and leave the actual block to check.

## Use the final match inside the block

This block saves its argument. We know only that the function's returned
value fits. The final match supplies `pending`, identifying the saved value
with that return. After inspecting the assignment we can reuse the range
proof for its operand. A positive width also lets the assignment store the
`some` tag.
-/

namespace ComplexityDocs.Verification.ArenaCompletion

open Complexity.Language Ram.LanguageCompiler

variable {program : Program []} {w limit depth cursor finalCursor : Nat}

private def saveAndReturn (τ : Ty) : Stmt [] [τ] τ :=
  .letPrim (.none τ) (.seq (Stmt.LocalReturn.store .here (.var (.there .here)))
    (.matchOption (.var .here) .skip (.ret (.var .here))))

example {τ : Ty} {entry finish : State [τ]} {returned : Value τ}
    (execution : Exec program (saveAndReturn τ) entry finish (.returned returned))
    (hw : 0 < w) (fits : ValueFits w returned) :
    ArenaReady execution w limit depth cursor cursor := by
  -- A range proof for the return alone cannot discharge block readiness.
  fail_if_success
    have : ArenaReady execution w limit depth cursor cursor :=
      ArenaReady.localReturn execution True.intro fits
  apply ArenaReady.localReturn execution True.intro fits
  intro middle body pending
  cases body
  change some entry.locals.head = some returned at pending
  cases Option.some.inj pending
  exact .assign _ _ _ ⟨Nat.one_lt_two_pow (Nat.ne_of_gt hw), fits⟩

/-!
## Commit a freshly allocated buffer

The enclosing function here has result type `Unit`. The local block saves a
buffer, and the commit copies it into an outer pending slot. Its payload
proof uses the length of the allocated buffer. The second goal checks the
allocation and assignment at the actual cursor. The buffer survives, so the
final cursor includes its full length.
-/

private def allocateAndCommit (n : Nat) : Stmt [] [.option (.buffer .nat)] .unit :=
  .letPrim (.none (.buffer .nat)) (.seq
    (.alloc (kind := .nat) (.nat n) (.nat 0)
      (Stmt.LocalReturn.store (.there .here) (.var .here)))
    (.matchOption (.var .here) .skip
      (Stmt.LocalReturn.store (.there (.there .here)) (.var .here))))

variable {entry finish : State [.option (.buffer .nat)]} {n : Nat}

example (execution : Exec program (allocateAndCommit n) entry finish .normal)
    (hw : 0 < w) (fits : n < 2 ^ w) (space : cursor + n ≤ limit) :
    ArenaReady execution w limit depth cursor (cursor + n) := by
  apply ArenaReady.commit execution hw
  · intro middle body payload selected
    cases body with
    | alloc saved =>
        cases saved
        change some (entry.heap.alloc (τ := .nat) n 0).1 = some payload at selected
        cases Option.some.inj selected
        exact fits
  · intro middle body
    cases body with
    | alloc saved =>
        cases saved
        exact .alloc (Nat.two_pow_pos w) space
          (.assign _ _ _ ⟨Nat.one_lt_two_pow (Nat.ne_of_gt hw), fits⟩)

/-!
## Check the limits

Even with a successful source execution, no choice of final cursor can
compensate for an unrepresentable tag, an oversized length or insufficient
space. The last case can fail even when the entire saved result fits.
-/

example (execution : Exec program (allocateAndCommit n) entry finish .normal)
    (missing : w = 0 ∨ 2 ^ w ≤ n ∨ limit < cursor + n) :
    ¬ ArenaReady execution w limit depth cursor finalCursor := by
  intro ready
  cases ready with
  | letPrim _ sequence =>
      cases sequence with
      | seqNormal allocated _ =>
          cases allocated with
          | alloc _ space saved =>
              cases saved with
              | assign _ _ _ fits =>
                  change 1 < 2 ^ w ∧ n < 2 ^ w at fits
                  change cursor + n ≤ limit at space
                  rcases missing with rfl | tooWide | tooLarge
                  · exact (by decide : ¬ 1 < 2 ^ (0 : Nat)) fits.1
                  · exact (not_lt_of_ge tooWide) fits.2
                  · exact (not_le_of_gt tooLarge) space

end ComplexityDocs.Verification.ArenaCompletion

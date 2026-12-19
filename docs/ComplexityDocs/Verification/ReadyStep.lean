/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Computability.Ram.Compiler.Language.Arena.ReadyStep

/-!
# Following a successful allocating execution

[Temporary storage](ComplexityDocs/Verification/Temporary.html) ·
[Local returns](ComplexityDocs/Verification/ArenaCompletion.html) ·
[Arena launches](ComplexityDocs/Verification/ArenaTotal.html)

Use `arena_ready_step` on an `ArenaReady` goal to expose one operation
of an existing execution. Use `arena_ready` to repeat structural steps,
split range conditions and apply local facts. The latter may leave
obligations. Use `solve | arena_ready` to require a closed proof.

## Two allocations with no release

Each allocation below exits its lexical binding. The objects still
occupy space. A normal sequence needs the cursor after its first statement.
For comparison, the temporary storage example releases one of the arrays
before allocating the other.
-/

namespace ComplexityDocs.Verification.ReadyStep

open Complexity.Language Ram.LanguageCompiler

variable {signatures : List Signature} {program : Program signatures}
  {entry finish : State []} {w limit depth cursor n m : Nat}

private def reserve (n : Nat) : Stmt signatures [] .unit :=
  .alloc (kind := .nat) (.nat n) (.nat 0) .skip

example (execution : Exec program (.seq (reserve n) (reserve m)) entry finish .normal)
    (room : cursor + n + m ≤ limit) :
    ArenaReady execution w limit depth cursor (cursor + n + m) := by
  fail_if_success solve | arena_ready
  have first : cursor + n ≤ limit := by omega
  arena_ready_step (middle := cursor + n)
  · arena_ready
  · arena_ready

/-- Dropping a binding alone cannot roll the cursor back. -/
example (execution : Exec program (reserve n) entry finish .normal) (positive : 0 < n) :
    ¬ ArenaReady execution w limit depth cursor cursor := by
  intro ready
  cases ready with
  | alloc _ _ body =>
      have retained := body.cursor_mono
      change cursor + n ≤ cursor at retained
      omega

/-!
## Loading an existing cell

A successful source read witnesses the legal index. A value loaded
from arbitrary memory still needs a word-range argument. The pass can
recover that value automatically for a freshly initialized array.
It stops here until the user supplies the premise about the stored cell.
-/

example {xs : Buffer .nat} {h : Heap} {after : State [.buffer .nat]}
    (execution : Exec program
      (.read (kind := .nat) (.var .here) (.nat 0) .skip : Stmt _ [.buffer .nat] .unit)
      ⟨Env.cons xs Env.empty, h⟩ after .normal)
    (size : xs.length < 2 ^ w)
    (small : ∀ x, h.read xs 0 = .ok x → x < 2 ^ w) :
    ArenaReady execution w limit depth cursor cursor := by
  fail_if_success solve | clear small; arena_ready
  arena_ready
  intro value loaded _ _ _
  exact ⟨small value loaded, by arena_ready⟩

/-!
## Which facts are reused?

The caller in `Examples.Language.ScopeCompiled` passes the returned
buffer's length from the source postcondition into the readiness proof.
`ArenaReady.resume_store_of_result` uses the actual pending slot after
the loop. If a value is already present, the fallback expression is
unused. When the slot is empty, the stored expression must give the
returned value. Neither case requires a second proof of the loop invariant.
The tag still needs a positive word width.
-/

example {τ : Ty} {Γ : List Ty} {slot : Var Γ (.option τ)} {value : Value τ}
    {alternative : Atom Γ τ} {start stop : State Γ}
    (execution : Exec program
      (Stmt.LocalReturn.resume (.var slot) (Stmt.LocalReturn.store slot alternative))
      start stop (.normal : Control .unit))
    (saved : stop.locals.get slot = some value) (positive : 0 < w)
    (fits : ValueFits w (τ := τ) value) :
    ArenaReady execution w limit depth cursor cursor := by
  exact ArenaReady.resume_store_of_result execution positive fits saved

end ComplexityDocs.Verification.ReadyStep

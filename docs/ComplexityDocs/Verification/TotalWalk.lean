/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Computability.Ram.Compiler.Language.Arena.TotalWalk

/-!
# Carry a source proof through a measured block

Use `ram_source_arena_walk using total as here` on an `ArenaMeasured`
or `ArenaReturns` goal. The supplied `TotalWP` proves termination of
that exact block from that entry state. For a generated function,
obtain it with `FunctionTotal.wp`. Use `ArenaReturns.observe total`
first to retain both its mathematical result and the resource bound.
See `Examples.Language.GuardedWriteMeasured` for a complete caller.

The walk handles primitive bindings, reads, standalone writes, writes
followed by another statement, branches, option matches, allocations,
scopes and terminal statements. It leaves the specialized proof named
`here` at other statements, including calls, loops and general sequences.
Use `ram_source_arena_step using total as here` to stop before the first
decision or access.

## A known guard

The source proof selects the same path as the measured derivation.
The unexecuted branch can be any statement, including an unpriced call.
-/

namespace ComplexityDocs.Verification.TotalWalk

open Complexity.Language Ram.LanguageCompiler

variable {signatures : List Signature} {program : Program signatures}
    {Γ : List Ty} {entry : State Γ} {w limit depth cursor : Nat}
    {normal : State Γ → Prop} {returned : Value .nat → State Γ → Prop}

example {guard : Atom Γ .bool} {other : Stmt signatures Γ .nat}
    (total : TotalWP program (.ite guard other .skip) normal returned entry)
    (selected : guard.eval entry.locals = false) :
    ArenaMeasured program w limit depth (.ite guard other .skip)
      (fun finish _ _ steps => normal finish ∧ steps = 2) entry cursor := by
  ram_source_arena_walk using total as here

/-!
## A read returning the loaded word

The source proof supplies a successful lookup, so no separate
`index < length` argument is needed. Both the view and the value
must fit. Even an unused read would require a representable value.
-/

example {xs : Atom Γ (.buffer .nat)} {i : Atom Γ .nat}
    (total : TotalWP program (.read xs i (.ret (.var .here))) normal returned entry)
    (len : (xs.eval entry.locals).length < 2 ^ w)
    (cells : ∀ value, entry.heap.read (xs.eval entry.locals) (i.eval entry.locals) =
      .ok value → value < 2 ^ w) :
    ArenaReturns program w limit depth (.read xs i (.ret (.var .here)))
      entry cursor cursor (readCodeSize + 4) := by
  fail_if_success solve | clear cells; ram_source_arena_walk using total as here; all_goals decide
  unfold ArenaReturns
  ram_source_arena_step using total as beforeRead
  ram_source_arena_walk using beforeRead as here
  decide

example {xs : Atom Γ (.buffer .nat)} {i : Atom Γ .nat}
    (large : entry.heap.read (xs.eval entry.locals) (i.eval entry.locals) = .ok (2 ^ w)) :
    ¬ ArenaMeasured program w limit depth (result := .nat) (.read xs i .skip)
      (fun _ _ _ _ => True) entry cursor := by
  rintro ⟨_, _, _, _, _, ready, outcome⟩
  cases ready with
  | read bufferFits indexFits fits suffix =>
    rename_i value finish loaded body
    rw [large] at loaded
    cases loaded
    exact Nat.lt_irrefl _ fits

/-!
## An option payload

The selected value appears in the payload branch. A word bound on that
value is still required to copy it into a new local.
-/

example {value : Atom Γ (.option .nat)}
    (total : TotalWP program (.matchOption value .skip .skip) normal returned entry)
    (fits : ∀ n, value.eval entry.locals = some n → n < 2 ^ w) :
    ArenaMeasured program w limit depth (result := .nat) (.matchOption value .skip .skip)
      (fun _ _ final steps => final = cursor ∧ steps ≤ 5) entry cursor := by
  ram_source_arena_walk using total as here
  all_goals first | apply fits; assumption | decide

/-!
## A return before an arbitrary suffix

The conditional jumps out of a sequence. The selected return costs four
instructions, the branch costs three, and short-circuiting the sequence
costs three. No bound on the skipped suffix appears in the proof.
-/

example {guard : Atom Γ .bool} {answer : Atom Γ .nat} {suffix : Stmt signatures Γ .nat}
    (total : TotalWP program (.seq (.ite guard (.ret answer) .skip) suffix)
      normal returned entry)
    (selected : guard.eval entry.locals = true)
    (fits : answer.eval entry.locals < 2 ^ w) :
    ArenaMeasured program w limit depth (.seq (.ite guard (.ret answer) .skip) suffix)
      (fun _ control final steps =>
        control = .returned (answer.eval entry.locals) ∧ final = cursor ∧ steps = 10)
      entry cursor := by
  apply ArenaMeasured.seq
  have branch := (TotalWP.seq_iff _ _).mp total
  ram_source_arena_walk using branch as child
  rfl

/-!
## Choose a stopping point

The original step tactic leaves a read intact, with totality specialized
to this fragment. A general sequence also remains available for a
client-selected composition rule.
-/

example {first second : Stmt signatures Γ .nat}
    (total : TotalWP program (.seq first second) normal returned entry)
    (continueFrom : TotalWP program (.seq first second) normal returned entry →
      ArenaMeasured program w limit depth (.seq first second)
        (fun _ _ _ steps => steps ≤ 40) entry cursor) :
    ArenaMeasured program w limit depth (.seq first second)
      (fun _ _ _ steps => steps ≤ 40) entry cursor := by
  ram_source_arena_walk using total as saved
  exact continueFrom saved

end ComplexityDocs.Verification.TotalWalk

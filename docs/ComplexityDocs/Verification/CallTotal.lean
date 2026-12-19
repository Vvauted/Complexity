/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Language.Syntax
import Complexity.Computability.Ram.Compiler.Language.Arena.CallBound
import Complexity.Computability.Ram.Compiler.Language.Arena.TotalWalk

/-!
# Continue after a measured call

Use `ram_source_arena_call measured using child carrying total as ...`
when you have both a measurement of the callee and source totality of
the caller at this call. The first six names designate the actual
returned state, value, cursor, core count, observations and result
range. The seventh is the caller's source proof at that exact return.
Its locals are the caller's locals extended by the returned value.
Its heap is the callee's final heap.

Supply `via embedding` after the names for an imported call. The
constructor in `Examples.Language.FreshReaderMeasured` advances the
cursor by its input length. The same caller proof justifies both the
empty path and the read on the nonempty path.

## One local call

This example isolates the continuation rule. The caller already has a
totality proof with a chosen result predicate. The measurement of the
callee needs no information about that predicate.
-/

namespace ComplexityDocs.Verification.CallTotal

open Complexity.Language Ram.LanguageCompiler

source_program Local where
  def echo (x : Nat) : Nat := do
    return x
  def relay (x : Nat) : Nat := do
    let y ← echo x
    return y

example {w limit cursor x : Nat} {heap : Heap} {result : Nat → Prop}
    (total : TotalWP Local.program Local.relayBody (fun _ => False)
      (fun value _ => result value) ⟨Local.relay_args x, heap⟩)
    (fits : x < 2 ^ w) :
    ArenaMeasured Local.program w limit 1 Local.relayBody
      (fun _ control last steps => ∃ value, control = .returned value ∧ last = cursor ∧
        steps ≤ callCost Local.program Local.echoId (4 + 2) + 4 ∧ result value)
      ⟨Local.relay_args x, heap⟩ cursor := by
  have child : ArenaMeasured Local.program w limit 0 Local.echoBody
      (fun _ control last steps => ∃ value, control = .returned value ∧
        last = cursor ∧ steps ≤ 4) ⟨Local.echo_args x, heap⟩ cursor :=
    .ret fits ⟨x, rfl, rfl, le_rfl⟩
  apply ArenaReturns.observe total
  unfold ArenaReturns
  ram_source_arena_call measured using child carrying total
    as finish value next steps observed word resumed
  rcases observed with ⟨rfl, charge⟩
  ram_source_arena_walk using resumed as finalFact
  arena_call_bound using charge

/-!
## A common price across branches

On a group of goals of the form
`callCost program fn (steps + 2) + suffix ≤ budget`, provide a proof
of `steps ≤ price`. The tactic combines closed suffix charges under a
maximum. The two initialization instructions are added to the child's
core price once. A suffix that depends on data needs its own estimate.
-/

example {signatures : List Signature} {p : Program signatures} {fn : Fin signatures.length}
    {steps price : Nat} (charge : steps ≤ price) :
    callCost p fn (steps + 2) + 5 ≤ callCost p fn (price + 2) + max 5 9 ∧
    callCost p fn (steps + 2) + 9 ≤ callCost p fn (price + 2) + max 5 9 := by
  constructor
  arena_call_bound using charge

example {signatures : List Signature} {p : Program signatures} {fn : Fin signatures.length}
    {steps price k : Nat} (charge : steps ≤ price) :
    callCost p fn (steps + 2) + k ≤ callCost p fn (price + 2) + k := by
  fail_if_success arena_call_bound using charge
  exact callCost_add_le charge le_rfl

end ComplexityDocs.Verification.CallTotal

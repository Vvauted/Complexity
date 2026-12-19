/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Computability.Ram.Compiler.Language.Arena.Measured.Allocation
import Complexity.Computability.Ram.Compiler.Language.Arena.Measured.Buffer
import Complexity.Computability.Ram.Compiler.Language.Arena.Measured.ReturnCall
import Complexity.Language.Syntax

/-!
# Passing a fresh buffer between calls

[Measured returns](ComplexityDocs/Verification/ArenaReturns.html) ·
[Arena launches](ComplexityDocs/Verification/ArenaTotal.html)

`roundTrip` allocates one cell through `pack` and reads it through `unpack`.
The second call needs a read at the heap left by the first call. It also
starts one word further into the arena. The two calls use the same nesting
depth because the first has returned before the second starts.
-/

namespace ComplexityDocs.Verification.ReturnCall

open Complexity.Language Ram.LanguageCompiler

source_program Box where
  def pack (x : Nat) : Buffer Nat := do
    let xs ← Buffer.alloc 1 x
    return xs

  def unpack (xs : Buffer Nat) : Nat := do
    let x ← xs.get 0
    return x

  def roundTrip (x : Nat) : Nat := do
    let xs ← pack x
    let y ← unpack xs
    return y

/-!
## State the handoff without a budget

The first postcondition proves exactly the read required by the second
precondition. A buffer whose length fits a word need not be readable.
-/

private theorem pack_total : FunctionTotal Box.program Box.packId (fun _ _ => True)
    (fun args _ xs finish => finish.read xs 0 = .ok args.head) := by
  ram_source_total_intro (x)
  intro h _
  refine (TotalWP.alloc_iff _ _ _).mpr ?_
  exact (TotalWP.ret_iff _).mpr (h.read_alloc (τ := .nat) x Nat.zero_lt_one)

private theorem unpack_total (x : Nat) : FunctionTotal Box.program Box.unpackId
    (fun args h => h.read args.head 0 = .ok x)
    (fun _ h y finish => y = x ∧ finish = h) := by
  ram_source_total_intro (xs)
  intro h loaded
  refine TotalWP.read loaded ?_
  exact (TotalWP.ret_iff _).mpr ⟨rfl, rfl⟩

/-!
## Measure the two helpers

The allocation initializes one word. Returning the two-field buffer costs
six steps and returning the scalar costs four. These are core bounds, so
the caller still pays for initialization of each function body.
-/

variable {w limit cursor x : Nat} {h : Heap} {xs : Buffer .nat}

private theorem pack_measured (positive : 0 < w) (small : x < 2 ^ w)
    (room : cursor + 1 ≤ limit) :
    ArenaReturns Box.program w limit 0 Box.packBody ⟨Box.pack_args x, h⟩
      cursor (cursor + 1) (14 * 1 + 18 + 6) := by
  refine ArenaMeasured.alloc small room ?_
  exact ArenaMeasured.ret (Nat.one_lt_two_pow positive.ne') ⟨_, rfl, rfl, le_rfl⟩

private theorem unpack_measured (loaded : h.read xs 0 = .ok x)
    (fits : xs.length < 2 ^ w) (small : x < 2 ^ w) :
    ArenaReturns Box.program w limit 0 Box.unpackBody ⟨Box.unpack_args xs, h⟩
      cursor cursor (readCodeSize + 4) := by
  refine ArenaMeasured.read loaded fits (Nat.two_pow_pos w) small ?_
  exact ArenaMeasured.ret small ⟨_, rfl, rfl, le_rfl⟩

/-!
## Compose the calls

Use `refine ArenaReturns.call callee specification input arguments ?_`.
Supply a measured body, its `FunctionTotal`, the source precondition at
the actual arguments and heap, then `EnvFits` for those arguments. The
remaining goal introduces the returned value, final heap, source
postcondition and `ValueFits`, in order. The rule adds two initialization
steps inside each `callCost`. The last four steps return the caller's result.
-/

example (positive : 0 < w) (small : x < 2 ^ w) (room : cursor + 1 ≤ limit) :
    ArenaReturns Box.program w limit 1 Box.roundTripBody ⟨Box.roundTrip_args x, h⟩
      cursor (cursor + 1)
      (callCost Box.program Box.packId (14 * 1 + 18 + 6 + 2) +
        (callCost Box.program Box.unpackId (readCodeSize + 4 + 2) + 4)) := by
  refine ArenaReturns.call (pack_measured positive small room) pack_total trivial ?_ ?_
  · exact EnvFits.cons (τ := .nat) (EnvFits.empty w) x small
  intro buffer middle loaded fits
  fail_if_success
    refine ArenaReturns.call (unpack_measured (cursor := cursor) loaded fits small)
      (unpack_total x) loaded ?_ ?_
  refine ArenaReturns.call (unpack_measured loaded fits small) (unpack_total x) ?_ ?_ ?_
  · fail_if_success solve | clear loaded; assumption
    exact loaded
  · exact EnvFits.cons (τ := .buffer .nat) (EnvFits.empty w) buffer fits
  intro y finish _ yFits
  exact ArenaMeasured.ret yFits ⟨_, rfl, rfl, le_rfl⟩

/-!
The first failed application tries to reuse the entry cursor. The second
check discards the read proof and tries to recover it from the remaining
assumptions. Both checks keep the successful proof on the generated body.
To publish a RAM invocation, supply the caller's own source contract and
launch to `ArenaReturns.execute`.
-/

end ComplexityDocs.Verification.ReturnCall

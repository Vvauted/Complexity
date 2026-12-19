/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Computability.Ram.Compiler.Language.Arena.Measured.ReturnStep

/-!
# Reusing a fixed-placement call at several sites

A caller can choose a different snapshot for each invocation. The three
premises may have different domains. Packing them fixes the function
identity but does not identify the caller's initial and final heaps.
-/

namespace Ram.LanguageCompiler

open Complexity.Language

/-- Collect separately proved contracts without requiring their input
predicates to coincide. Use `FixedContract.mk` to infer all indices. -/
structure FixedContract {signatures : List Signature}
    (program : Complexity.Language.Program signatures) (w depth : Nat)
    (fn : Fin signatures.length) (feasible pre priced : Env (signatures.get fn).params → Heap → Prop)
    (post : Env (signatures.get fn).params → Heap → Value (signatures.get fn).result → Heap → Prop)
    (bound : Env (signatures.get fn).params → Heap → Nat) : Prop where
  realizable : FunctionRealizable program w depth fn feasible
  total : FunctionTotal program fn pre post
  cost : FunctionCostBound program fn priced bound

namespace FixedContract

/-- Embed in the same program for a call to a local function. -/
theorem localSlot {signatures : List Signature} {program : Complexity.Language.Program signatures}
    {w depth fn feasible pre priced post bound}
    (_h : FixedContract program w depth fn feasible pre priced post bound) :
    program.Embeds (SignatureMap.refl signatures) program :=
  Complexity.Language.Program.Embeds.refl program

end FixedContract

/-- Reuse a fixed contract. The continuation receives the actual heap,
source postcondition and result range. Siblings share the available depth.
An omitted embedding selects a local call. -/
syntax "arena_invoke_fixed" &"contract" term:max (&"via" term:max)? : tactic

macro_rules
  | `(tactic| arena_invoke_fixed contract $evidence $[via $emb]?) => do
    let h ← `(ident| packed)
    let embedding ← match emb with
      | some e => pure e
      | none => `(FixedContract.localSlot $h)
    `(tactic| (
      have $h := $evidence
      arena_invoke_fixed using
        (FunctionRealizable.mono_depth (FixedContract.realizable $h) ?_),
        (FixedContract.total $h), (FixedContract.cost $h) via $embedding
      all_goals try clear $h))

end Ram.LanguageCompiler

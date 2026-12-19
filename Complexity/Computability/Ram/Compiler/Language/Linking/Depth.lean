/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Computability.Ram.Compiler.Language.DepthBound
import Complexity.Computability.Ram.Compiler.Language.Linking.Realization

/-!
# Function nesting bounds across imports

An actual-body embedding preserves the capacity needed to realize a returning
execution with the same word width, final state and result. The bound remains
conditional on successful execution.
-/

namespace Ram.LanguageCompiler.FunctionDepthBound

open Complexity.Language

private theorem cast_iff {signatures : List Signature}
    (program : Complexity.Language.Program signatures) (fn : Fin signatures.length)
    {signature : Signature} (same : signatures[fn] = signature)
    (pre : Env signature.params → Heap → Prop) (depth : Env signature.params → Heap → Nat) :
    FunctionDepthBound program fn
        (cast (congrArg (fun s => Env s.params → Heap → Prop) same.symm) pre)
        (cast (congrArg (fun s => Env s.params → Heap → Nat) same.symm) depth) ↔
      let body := cast (congrArg (fun s => Complexity.Language.Stmt signatures
        s.params s.result) same) (program.body fn)
      ∀ args heap, pre args heap → ∀ {w capacity finish value},
        RealizedExec program w capacity body ⟨args, heap⟩ finish (.returned value) →
          RealizedExec program w (depth args heap) body ⟨args, heap⟩ finish (.returned value) := by
  cases same
  rfl

variable {source target : List Signature}
    {sourceProgram : Complexity.Language.Program source}
    {targetProgram : Complexity.Language.Program target} {map : SignatureMap source target}
    (embedded : sourceProgram.Embeds map targetProgram) {fn : Fin source.length}
    {pre : Env source[fn].params → Heap → Prop} {depth : Env source[fn].params → Heap → Nat}

include embedded

/-- Linking preserves and reflects argument- and heap-dependent nesting bounds. -/
theorem renameCalls_iff :
    FunctionDepthBound targetProgram (map.toFun fn)
        (cast (congrArg (fun s => Env s.params → Heap → Prop) (map.signature_eq fn).symm) pre)
        (cast (congrArg (fun s => Env s.params → Heap → Nat) (map.signature_eq fn).symm) depth) ↔
      FunctionDepthBound sourceProgram fn pre depth := by
  rw [cast_iff targetProgram (map.toFun fn) (map.signature_eq fn)]
  change (∀ args heap, pre args heap → ∀ {w capacity finish value},
    RealizedExec targetProgram w capacity (map.body targetProgram fn)
      ⟨args, heap⟩ finish (.returned value) →
    RealizedExec targetProgram w (depth args heap) (map.body targetProgram fn)
      ⟨args, heap⟩ finish (.returned value)) ↔ _
  rw [embedded fn]
  constructor
  · intro bound args heap input w capacity finish value execution
    exact (bound args heap input (execution.renameCalls embedded)).of_renameCalls embedded
  · intro bound args heap input w capacity finish value execution
    exact (bound args heap input (execution.of_renameCalls embedded)).renameCalls embedded

/-- Reuse a function's internal nesting bound in the importing program. -/
theorem renameCalls (bound : FunctionDepthBound sourceProgram fn pre depth) :
    FunctionDepthBound targetProgram (map.toFun fn)
      (cast (congrArg (fun s => Env s.params → Heap → Prop) (map.signature_eq fn).symm) pre)
      (cast (congrArg (fun s => Env s.params → Heap → Nat) (map.signature_eq fn).symm) depth) :=
  (renameCalls_iff embedded).mpr bound

end Ram.LanguageCompiler.FunctionDepthBound

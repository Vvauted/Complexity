/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Computability.Ram.Compiler.Language.Linking.Depth
import Complexity.Computability.Ram.Compiler.Language.Linking.Verification
import Complexity.Computability.Ram.Compiler.Language.WorkDepth

/-!
# Work and call depth across imports

An embedding of the function bodies preserves both bounds at the same
arguments and entry heap.
-/

namespace Ram.LanguageCompiler.FunctionWorkDepth

open Complexity.Language

/-- Reuse a paired bound at the imported function's slot, transporting its
precondition, work and depth along the same signature equality. -/
theorem renameCalls {source target : List Signature}
    {sourceProgram : Complexity.Language.Program source}
    {targetProgram : Complexity.Language.Program target} {map : SignatureMap source target}
    (embedded : sourceProgram.Embeds map targetProgram) {fn : Fin source.length}
    {pre : Env source[fn].params → Heap → Prop} {work depth : Env source[fn].params → Heap → Nat}
    (bound : FunctionWorkDepth sourceProgram fn pre work depth) :
    FunctionWorkDepth targetProgram (map.toFun fn)
      (cast (congrArg (fun s => Env s.params → Heap → Prop) (map.signature_eq fn).symm) pre)
      (cast (congrArg (fun s => Env s.params → Heap → Nat) (map.signature_eq fn).symm) work)
      (cast (congrArg (fun s => Env s.params → Heap → Nat) (map.signature_eq fn).symm) depth) :=
  ⟨FunctionCostBound.renameCalls embedded bound.cost,
    FunctionDepthBound.renameCalls embedded bound.depth⟩

end Ram.LanguageCompiler.FunctionWorkDepth

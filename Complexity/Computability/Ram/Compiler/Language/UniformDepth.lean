/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Computability.Ram.Compiler.Language.WorkDepth

/-!
# Pairing work with uniform call depth

An input-dependent work contract can reuse a uniform depth proof on its domain.
-/

namespace Ram.LanguageCompiler

open Complexity.Language

/-- Restrict the uniform depth proof to the work precondition, retaining
the original work bound on the same function and heap. -/
theorem FunctionWorkDepth.of_uniform_depth
    {signatures : List Signature} {program : Complexity.Language.Program signatures}
    {fn : Fin signatures.length} {pre : Env signatures[fn].params → Heap → Prop}
    {work : Env signatures[fn].params → Heap → Nat} {d : Nat}
    (cost : FunctionCostBound program fn pre work)
    (depth : FunctionDepthBound program fn (fun _ _ => True) (fun _ _ => d)) :
    FunctionWorkDepth program fn pre work (fun _ _ => d) :=
  ⟨cost, fun args heap _ => depth args heap trivial⟩

end Ram.LanguageCompiler

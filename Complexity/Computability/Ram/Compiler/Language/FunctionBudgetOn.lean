/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Computability.Ram.Compiler.Language.WorkDepth

/-!
# Function budgets on a specified domain

`FunctionBudget` covers all inputs. Here an external mathematical parameter
may determine the domain and both bounds before the arguments and heap are
introduced. Totality and realizability remain separate obligations.
-/

namespace Ram.LanguageCompiler

open Complexity.Language

/-- One pair of bounds for all realized returns satisfying the input predicate. -/
structure FunctionBudgetOn {signatures : List Signature}
    (program : Complexity.Language.Program signatures) (fn : Fin signatures.length)
    (pre : Env signatures[fn].params → Heap → Prop) where
  /-- Body instructions including return-flag initialization. -/
  work : Nat
  /-- Internal call levels excluding the entry frame. -/
  depth : Nat
  /-- Both bounds hold on the same domain at every word width. -/
  property : FunctionWorkDepth program fn pre (fun _ _ => work) (fun _ _ => depth)

end Ram.LanguageCompiler

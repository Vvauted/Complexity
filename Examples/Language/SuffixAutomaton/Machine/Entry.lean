/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Examples.Language.SuffixAutomaton.Program
import Examples.Language.SuffixAutomaton.Machine.Table
import Complexity.Computability.Ram.Compiler.Language.Arena.ReadRange

/-! # Loop entry coordinates -/

namespace Complexity.Language.Examples.SuffixAutomaton

open Ram.LanguageCompiler SAM.extend_loop1

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

/-- Generated coordinates of the two mutable variables and four arguments. -/
def entry (xs : Buffer .nat) (last f b p q : Nat) (h : Heap) :
    Complexity.Language.State [.nat, .nat, .buffer .nat, .nat, .nat, .nat] :=
  ⟨View.symm (q, p, xs, last, f, b, ()), h⟩


end Complexity.Language.Examples.SuffixAutomaton

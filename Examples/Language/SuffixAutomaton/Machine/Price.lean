/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Examples.Language.SuffixAutomaton.Program
import Complexity.Computability.Ram.Compiler.Language.Arena.Measured.RankedLoop

/-! # Compiler charges for an extension round -/

namespace Complexity.Language.Examples.SuffixAutomaton

open Ram.LanguageCompiler SAM.extend_loop1

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def testPrice := fragment_cost% SAM.program Guard
def bodyPrice := fragment_cost% SAM.program Body

/-- One continuation per edge change plus initialization and at most one split. -/
def loopPrice (i r : Nat) :=
  RankedLoop.bound testPrice.val bodyPrice.val (i+r+2)

end Complexity.Language.Examples.SuffixAutomaton

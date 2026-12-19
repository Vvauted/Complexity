/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Language.Syntax
import Complexity.Program.Syntax
import Complexity.Computability.Ram.Compiler.Language.Program.ParsedMeasured
import Complexity.Computability.Ram.Compiler.Language.Program.WrapperTactic
import Complexity.Computability.Ram.Compiler.Language.Program.ArrayRead
import Complexity.Computability.Ram.Compiler.Language.Buffer.Replicate.Ready

/-!
# Writing and verifying programs on word arrays

A focused authoring import for parsed programs with wrapper calls, defaulted
reads and initialized allocations. `Complexity.Program.ParsedTimeSpace` remains
the smaller import for specifying a problem. For a complete proof, see
[Expanding a run](##Examples.Language.ExpandRun).
-/

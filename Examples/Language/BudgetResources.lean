/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Examples.Language.RelayProgram
import Examples.Language.ChoiceProgram
import Complexity.Computability.Ram.Compiler.Language.Program.Budget

/-!
# A uniform instruction bound with and without in-place writes

The same publication rule handles a conditional relay on two arrays
and a selector on three scalar inputs. The source theorem supplies a
successful return. Function budgets account for the actual calls. The
registered input layout determines the storage comparison left below.
-/

namespace Complexity.Language.Examples

open Complexity.Program Ram.LanguageCompiler

/-- The two array lookups and conditional writes take constant instruction
time. The preloaded arrays still count towards physical space. -/
theorem Offer.relay_resources :
    Offer.relayProgram.TimeSpaceOParsed some Offer.relayLegal (fun _ => 1)
      (fun x => x.1.size + x.2.1.size) := by
  refine TimeSpaceOParsed.of_functionBudget Offer.relayProgram_correct Offer.relayBudget ?_
  program_envelope =>
    intro x _
    change 1 + x.2.1.size + x.1.size ≤ _
    rw [Nat.add_assoc, Nat.add_comm x.2.1.size]

/-- The initial scalar layout and the live frames both have fixed size. -/
theorem Choice.choice_resources :
    Choice.choiceProgram.TimeSpaceOParsed some (fun _ => True) (fun _ => 1) (fun _ => 1) := by
  refine TimeSpaceOParsed.of_functionBudget Choice.choiceProgram_correct Choice.choiceBudget ?_
  program_envelope =>
    intro x _
    change 1 ≤ _

end Complexity.Language.Examples

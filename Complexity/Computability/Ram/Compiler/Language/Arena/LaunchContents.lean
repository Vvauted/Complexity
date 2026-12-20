/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Computability.Ram.Compiler.Language.Arena.FunctionExecution

/-! # Cell values observed at a physical arena launch -/

namespace Ram.LanguageCompiler

open Complexity.Language

/-- Every cell in a view of the launch heap fits the launch word width. -/
theorem FunctionArenaLaunch.contents_lt_wordBound
    {signatures : List Signature} {program : Complexity.Language.Program signatures}
    {fn : Fin signatures.length} {w depth limit cursor : Nat} {placement : Nat → Word w}
    {args : Env signatures[fn].params} {heap : Heap} {entry : Source.State w}
    {kind : CellTy} {xs : Buffer kind} {a : Array (CellValue kind)}
    (launch : FunctionArenaLaunch program fn depth limit placement args heap cursor entry)
    (observed : xs.Contents heap a) :
    ∀ i (hi : i < a.size), cellToNat a[i] < 2 ^ w :=
  fun _ hi => (launch.arena.heapRep.read (observed.read hi)).2.2

end Ram.LanguageCompiler

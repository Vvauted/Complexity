/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Language.Syntax
import Complexity.Computability.Ram.Compiler.Language.LaunchTactic

/-!
# Passing two successive links to a preloaded function

The caller follows two links in a borrowed view. The first read supplies
the index of the second. The last value only needs to fit a word because
the function stores it without dereferencing it. These examples establish
launch conditions. A contract for the update would separately describe
the observed links and the effect of the store.
-/

namespace Complexity.Language.Examples.LaunchReads

open Ram.LanguageCompiler

source_program Links where
  def shortcut (xs : Buffer Nat) (i : Nat) (mid : Nat) (dst : Nat) : Nat := do
    let old ← xs.get i
    if old == mid then
      xs.set i dst
    return old

variable {w limit : Nat} {placement : Nat → Ram.Word w}
  {h prior : Heap} {e : Ram.Source.State w} {xs : Buffer .nat} {i mid dst : Nat}
  (capacity : FunctionCapacity Links.program Links.shortcutId w 0 limit)
  (memory : HeapRep placement limit h e)
  (first : h.read xs i = .ok mid)

include capacity memory first

/-- Both reads refer to the heap represented at this entry. No separate
range assumptions on the three natural arguments are needed. -/
theorem launch (second : h.read xs mid = .ok dst) :
    FunctionLaunch Links.program Links.shortcutId 0 limit placement
      (Links.shortcut_args xs i mid dst) h e := by
  ram_launch capacity, memory

-- The first read alone gives no bound on an independent destination.
example (fits : dst < 2 ^ w) :
    FunctionLaunch Links.program Links.shortcutId 0 limit placement
      (Links.shortcut_args xs i mid dst) h e := by
  fail_if_success
    solve
    | clear fits
      ram_launch capacity, memory
  ram_launch capacity, memory

-- A different heap cannot supply the destination range via the current
-- representation. A word bound proved at the old entry remains numerical.
example {oldEntry : Ram.Source.State w} (oldMemory : HeapRep placement limit prior oldEntry)
    (past : prior.read xs mid = .ok dst) :
    FunctionLaunch Links.program Links.shortcutId 0 limit placement
      (Links.shortcut_args xs i mid dst) h e := by
  ram_launch capacity, memory using [past]
  guard_target = dst < 2 ^ w
  exact (oldMemory.read past).2.2

end Complexity.Language.Examples.LaunchReads

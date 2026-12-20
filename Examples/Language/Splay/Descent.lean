/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Data.Tree.Basic
import Complexity.Tactic.BranchInduction

/-!
# Induction on the two-level descent of a splay access

The comparison guards and selected grandchild are shared by source and
resource proofs. Each proof chooses its own predicate on the original tree.
-/

namespace Complexity.Language.Examples.Splay

/-- Split on the root and selected child comparisons. Each recursive case
supplies the hypothesis for the selected grandchild, including an empty one.
The motive may quantify over fresh arguments, heaps and input conditions. -/
def splayInduction (key : Nat → Nat) (query : Nat) := branch_induction (t : Tree Nat) =>
  induction t using Tree.brecOn
  rename_i tree below
  cases tree with
  | nil =>
    clear below
    branch_case empty
  | node z a b =>
    rcases Nat.lt_trichotomy query (key z) with l | e | r
    · cases a with
      | nil =>
        clear below
        branch_case leftEnd
      | node y x c =>
        rcases Nat.lt_trichotomy query (key y) with u | v | w
        · have ih : motive x := by
            solve_by_elim only [below, PProd.fst, PProd.snd]
          clear below
          branch_case leftLeft
        · clear below
          branch_case leftHit
        · have ih : motive c := by
            solve_by_elim only [below, PProd.fst, PProd.snd]
          clear below
          branch_case leftRight
    · clear below
      branch_case hit
    · cases b with
      | nil =>
        clear below
        branch_case rightEnd
      | node y c x =>
        rcases Nat.lt_trichotomy query (key y) with u | v | w
        · have ih : motive c := by
            solve_by_elim only [below, PProd.fst, PProd.snd]
          clear below
          branch_case rightLeft
        · clear below
          branch_case rightHit
        · have ih : motive x := by
            solve_by_elim only [below, PProd.fst, PProd.snd]
          clear below
          branch_case rightRight

end Complexity.Language.Examples.Splay

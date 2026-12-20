/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Language.Tactic.ObservationRules
import Lean.Meta.Tactic.Intro
import Lean.Meta.Tactic.Subst

/-!
# Enter a contract at its actual values

The hypotheses of a call continuation name its returned value, heap and
postcondition. Keep projections of a conjunction available throughout
the continuation. Eliminate only these newly introduced variables when
the postcondition identifies them. A relation alone is still useful,
but does not equate old and new heaps.
-/

namespace Complexity.Language.SourceContract

open Lean Meta

/-- Open a three-binder contract. With `exactInput`, require an equality
that eliminates the first binder, as in an exact argument environment.
Otherwise leave either binder in scope if no identification is available. -/
def enter (g : MVarId) (exactInput := false)
    (prepare : Lean.Expr → MetaM Lean.Expr := fun p => pure p) : MetaM MVarId := do
  let (xs, g) ← g.introN 3
  let g ← g.withContext do
    let post := mkFVar xs[2]!
    let t ← instantiateMVars (← inferType post)
    let type ← whnf t
    if !type.isAppOf ``And then
      let u ← prepare t
      if t == u then return g
      return (← g.note (← mkFreshUserName `observed) post (some u)).2
    let mut next := g
    for (proof, fact) in ← Observations.conjuncts post type do
      let (_, goal) ← next.note (← mkFreshUserName `observed) proof (some (← prepare fact))
      next := goal
    return next
  let g := (← substVar? g xs[1]!).getD g
  if let some goal ← substVar? g xs[0]! then return goal
  if exactInput then failure
  return g

end Complexity.Language.SourceContract

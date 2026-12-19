/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Lean.Elab.Tactic

/-!
# Diagnostics for word-safety proofs

Enable `trace.Complexity.arenaPath` locally. Each line gives one phase,
its raw allocation counter delta, elapsed nanoseconds and the number of
unsolved goals in focus. These diagnostics measure elaboration, not RAM
steps or independent kernel replay. A failed probe may roll back its trace.
-/

namespace Ram.LanguageCompiler.PathTactic

open Lean Elab Tactic

initialize registerTraceClass `Complexity.arenaPath

/-- Raw heartbeat differences and wall time cover just the indicated
phase. The trace intentionally omits program terms and context data. -/
def measure {α : Type} (label : String) (k : TacticM α) : TacticM α := do
  unless ← isTracingEnabledFor `Complexity.arenaPath do return ← k
  let start ← IO.monoNanosNow
  let before ← IO.getNumHeartbeats
  try
    return ← k
  finally
    let used := (← IO.getNumHeartbeats) - before
    let nanos := (← IO.monoNanosNow) - start
    let count := (← getUnsolvedGoals).length
    trace[Complexity.arenaPath] "{label} ticks={used} ns={nanos} goals={count}"

end Ram.LanguageCompiler.PathTactic

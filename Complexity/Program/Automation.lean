/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Analysis.AmortizedTactic
import Complexity.Program.ParsedResources
import Complexity.Program.IndexedTotal
import Complexity.Program.ArraySeparation
import Complexity.Computability.Ram.Compiler.Language.Arena.Completion
import Complexity.Computability.Ram.Compiler.Language.Arena.LaunchTotal
import Complexity.Computability.Ram.Compiler.Language.Arena.Measured.BodyToll
import Complexity.Computability.Ram.Compiler.Language.Arena.Measured.Certified
import Complexity.Computability.Ram.Compiler.Language.Arena.Measured.CallBody
import Complexity.Computability.Ram.Compiler.Language.Arena.Measured.ExecuteTactic
import Complexity.Computability.Ram.Compiler.Language.Arena.Measured.MeasureCalls
import Complexity.Computability.Ram.Compiler.Language.Arena.Measured.TraceTactic
import Complexity.Computability.Ram.Compiler.Language.Arena.Measured.FragmentCost
import Complexity.Computability.Ram.Compiler.Language.Arena.Measured.FunctionBudget
import Complexity.Computability.Ram.Compiler.Language.Arena.Measured.WorkDepth
import Complexity.Computability.Ram.Compiler.Language.Arena.Measured.FromMeasurement
import Complexity.Computability.Ram.Compiler.Language.Arena.Measured.BudgetExecution
import Complexity.Computability.Ram.Compiler.Language.Arena.Measured.Locals
import Complexity.Computability.Ram.Compiler.Language.Arena.Measured.RankedLoop
import Complexity.Computability.Ram.Compiler.Language.Arena.Measured.Return
import Complexity.Computability.Ram.Compiler.Language.Arena.Measured.ReturnCall
import Complexity.Computability.Ram.Compiler.Language.Arena.Measured.ReturnStep
import Complexity.Computability.Ram.Compiler.Language.Arena.Measured.ReturningPost
import Complexity.Computability.Ram.Compiler.Language.Arena.Measured.Resume
import Complexity.Computability.Ram.Compiler.Language.Arena.Measured.FramedCall
import Complexity.Computability.Ram.Compiler.Language.Arena.LaunchInputs
import Complexity.Computability.Ram.Compiler.Language.Arena.Measured.FixedCall
import Complexity.Computability.Ram.Compiler.Language.Arena.Measured.FixedCallSeq
import Complexity.Computability.Ram.Compiler.Language.Arena.Measured.FixedContract
import Complexity.Computability.Ram.Compiler.Language.Arena.Measured.AccessTotal
import Complexity.Computability.Ram.Compiler.Language.Arena.Measured.ChoiceTotal
import Complexity.Computability.Ram.Compiler.Language.Arena.Measured.ScopeTotal
import Complexity.Computability.Ram.Compiler.Language.Arena.TotalWalk
import Complexity.Computability.Ram.Compiler.Language.Arena.Measured.CallTotal
import Complexity.Computability.Ram.Compiler.Language.Arena.Measured.SequenceTotal
import Complexity.Computability.Ram.Compiler.Language.Arena.CallBound
import Complexity.Computability.Ram.Compiler.Language.Arena.FunctionPrice
import Complexity.Computability.Ram.Compiler.Language.Arena.Measured.RepresentedExecution
import Complexity.Computability.Ram.Compiler.Language.Arena.Measured.Sum
import Complexity.Computability.Ram.Compiler.Language.Arena.ReadyStep
import Complexity.Computability.Ram.Compiler.Language.Arena.ReadRange
import Complexity.Computability.Ram.Compiler.Language.Arena.ReadFacts
import Complexity.Computability.Ram.Compiler.Language.Arena.ReadBound
import Complexity.Computability.Ram.Compiler.Language.Arena.PathReady
import Complexity.Computability.Ram.Compiler.Language.Arena.PathTrace
import Complexity.Computability.Ram.Compiler.Language.Arena.PathTactic
import Complexity.Computability.Ram.Compiler.Language.Arena.Temporary
import Complexity.Computability.Ram.Compiler.Language.ArgumentTactic
import Complexity.Computability.Ram.Compiler.Language.WorkDepthTactic
import Complexity.Computability.Ram.Compiler.Language.UniformDepth
import Complexity.Computability.Ram.Compiler.Language.CostEquation
import Complexity.Computability.Ram.Compiler.Language.LocalCalls
import Complexity.Computability.Ram.Compiler.Language.SelectedInputs
import Complexity.Computability.Ram.Compiler.Language.RealizationSafety
import Complexity.Computability.Ram.Compiler.Language.BufferAccess
import Complexity.Computability.Ram.Compiler.Language.CallSeries
import Complexity.Computability.Ram.Compiler.Language.CallSeries.Amortized
import Complexity.Computability.Ram.Compiler.Language.CallSeries.Frame
import Complexity.Computability.Ram.Compiler.Language.FunctionBudget
import Complexity.Computability.Ram.Compiler.Language.Realization.ReachableTactic
import Complexity.Computability.Ram.Compiler.Language.Linking.Budget
import Complexity.Computability.Ram.Compiler.Language.FunctionContract
import Complexity.Computability.Ram.Compiler.Language.FunctionPrice
import Complexity.Computability.Ram.Compiler.Language.Heap.ViewRange
import Complexity.Computability.Ram.Compiler.Language.LocalsTactic
import Complexity.Computability.Ram.Compiler.Language.Program.MeasuredFootprint
import Complexity.Computability.Ram.Compiler.Language.Program.ArrayPrefix
import Complexity.Computability.Ram.Compiler.Language.Program.FrameBounds
import Complexity.Computability.Ram.Compiler.Language.Program.ReservedInput
import Complexity.Computability.Ram.Compiler.Language.Program.DepthFootprint
import Complexity.Computability.Ram.Compiler.Language.Program.ReservedBases
import Complexity.Computability.Ram.Compiler.Language.Program.Budget
import Complexity.Computability.Ram.Compiler.Language.Program.StaticBudget
import Complexity.Computability.Ram.Compiler.Language.Program.Headroom
import Complexity.Computability.Ram.Compiler.Language.Program.WordHeadroom
import Complexity.Computability.Ram.Compiler.Language.Program.Reservation
import Complexity.Computability.Ram.Compiler.Language.Program.ScalarFootprint
import Complexity.Computability.Ram.Compiler.Language.Program.Asymptotics
import Complexity.Computability.Ram.Compiler.Language.Arena.Space.Automation
import Complexity.Language.Heap.Automation
import Complexity.Language.Syntax.Induction
import Complexity.Language.Tactic.Observations
import Complexity.Language.Tactic.SourceTrace
import Complexity.Language.Heap.CellUpdate
import Complexity.Language.Heap.CellObservation
import Complexity.Language.Heap.UpdatedView
import Complexity.Language.Heap.ViewHistory
import Complexity.Language.Heap.Exchange
import Complexity.Language.Heap.Swap
import Complexity.Language.Heap.Observation
import Complexity.Language.Heap.FrameRead
import Complexity.Language.Heap.ReadPredicate
import Complexity.Language.Eval.CellSpec
import Complexity.Language.Eval.ViewAutomation
import Complexity.Language.Heap.MapPrefix
import Complexity.Language.Eval.Replay
import Complexity.Language.Verification.Entry
import Complexity.Data.Array.WriteEffect
import Complexity.Data.Array.PermOn
import Complexity.Data.Array.PermProperty
import Complexity.Language.Verification.CallBody
import Complexity.Language.Verification.CallDescent
import Complexity.Language.Verification.CertifiedBranch
import Complexity.Language.Verification.LoopInduction
import Complexity.Language.Verification.Path
import Complexity.Tactic.BranchInduction
import Complexity.Tactic.BranchSteps

/-!
# Proof automation for program authors

This import combines source induction, replay and WP paths, measured calls, paired
work and depth, pointwise resource envelopes, growth comparisons, heap
frames and physical address covers. Array certificates
remain opt-in with `open scoped Complexity.Program.ArrayCertificates`.
For statements alone prefer `Complexity.Program.ParsedTimeSpace`.
-/

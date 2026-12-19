import Complexity.Language.Syntax
import Complexity.Computability.Ram.Compiler.Language.Arena.LaunchInputs
import Complexity.Computability.Ram.Compiler.Language.ArgumentTactic
import Complexity.Computability.Ram.Compiler.Language.Arena.FunctionExecution

/-!
# Launching a masked lookup

The payload pairs a data view with a fallback word. Entry checks do not
establish that either read succeeds, even when both views have contents.
-/

namespace LaunchInputs

open Complexity.Language Ram Ram.LanguageCompiler

source_program Masked where
  def lookup (flags : Buffer .bool) (i : Nat) (payload : Buffer .nat × Nat) : Nat := do
    let enabled ← flags.get i
    if enabled then
      let values := payload.1
      let x ← values.get i
      return x
    return payload.2

variable {w depth limit cursor i fallback : Nat} {placement : Nat → Word w}
    {entry : Source.State w} {heap prior : Heap}
    {flags : Buffer .bool} {values : Buffer .nat}
    {bits : Array Bool} {data : Array Nat}

/-- Assemble entry from two observations and the mathematical input sizes. -/
theorem launch
    (cap : FunctionCapacity Masked.program Masked.lookupId w depth limit)
    (arena : ArenaRep placement cursor limit heap entry)
    (mask : flags.Contents heap bits) (source : values.Contents heap data)
    (hb : bits.size < 2 ^ w) (hd : data.size < 2 ^ w)
    (hi : i < 2 ^ w) (hf : fallback < 2 ^ w) :
    FunctionArenaLaunch Masked.program Masked.lookupId depth limit placement
      (Masked.lookup_args flags i (values, fallback)) heap cursor entry := by
  constructor <;>
    simp_all [Masked.lookup_args, mask.size_eq, source.size_eq, mask.valid.rooted, source.valid.rooted]

/-- A prior observation suffices for a root after shape growth. Contents
of the data view may have changed. -/
theorem rootsAfterGrowth (mask : flags.Contents heap bits)
    (source : values.Contents prior data) (growth : prior.ShapeExtends heap) :
    (Masked.lookup_args flags i (values, fallback)).Rooted heap := by
  simp [Masked.lookup_args, mask.valid.rooted, source.valid.rooted.mono growth]

/-- Isolate the missing evidence at each of the four launch fields.
The data observation is deliberately at the prior heap. -/
theorem checkPremises
    (cap : FunctionCapacity Masked.program Masked.lookupId w depth limit)
    (arena : ArenaRep placement cursor limit heap entry)
    (mask : flags.Contents heap bits) (source : values.Contents prior data)
    (growth : prior.ShapeExtends heap)
    (hb : bits.size < 2 ^ w) (hd : data.size < 2 ^ w)
    (hi : i < 2 ^ w) (hf : fallback < 2 ^ w) :
    FunctionArenaLaunch Masked.program Masked.lookupId depth limit placement
      (Masked.lookup_args flags i (values, fallback)) heap cursor entry := by
  have complete : FunctionArenaLaunch Masked.program Masked.lookupId depth limit placement
      (Masked.lookup_args flags i (values, fallback)) heap cursor entry := by
    constructor <;>
      simp_all [Masked.lookup_args, mask.size_eq, source.size_eq, mask.valid.rooted,
        source.valid.rooted.mono growth]
  clear complete
  fail_if_success
    clear cap
    constructor <;>
      simp_all [Masked.lookup_args, mask.size_eq, source.size_eq, mask.valid.rooted,
        source.valid.rooted.mono growth]
    done
  fail_if_success
    clear arena
    constructor <;>
      simp_all [Masked.lookup_args, mask.size_eq, source.size_eq, mask.valid.rooted,
        source.valid.rooted.mono growth]
    done
  constructor
  · fail_if_success (clear cap; assumption)
    guard_target = FunctionCapacity Masked.program Masked.lookupId w depth limit
    exact cap
  · have := mask.size_eq
    have := source.size_eq
    fail_if_success (clear hf; ram_arguments; done)
    simp only [Masked.lookup_args, EnvFits.cons_iff, EnvFits.empty, ValueFits,
      ← mask.size_eq, ← source.size_eq, hb, hd, hi, true_and, and_true]
    guard_target = fallback < 2 ^ w
    exact hf
  · fail_if_success (clear growth; simp [Masked.lookup_args, mask.valid.rooted, *]; done)
    simp [Masked.lookup_args, mask.valid.rooted]
    guard_target = values.Rooted heap
    exact source.valid.rooted.mono growth
  · fail_if_success (clear arena; assumption)
    guard_target = ArenaRep placement cursor limit heap entry
    exact arena

#print axioms checkPremises
#print axioms launch
#print axioms rootsAfterGrowth

/-- Recover both descriptor bounds from the observed sizes. -/
theorem launchReplay
    (cap : FunctionCapacity Masked.program Masked.lookupId w depth limit)
    (arena : ArenaRep placement cursor limit heap entry)
    (mask : flags.Contents heap bits) (source : values.Contents heap data)
    (hb : bits.size < 2 ^ w) (hd : data.size < 2 ^ w)
    (hi : i < 2 ^ w) (hf : fallback < 2 ^ w) :
    FunctionArenaLaunch Masked.program Masked.lookupId depth limit placement
      (Masked.lookup_args flags i (values, fallback)) heap cursor entry := by
  arena_launch

/-- Retain the root through explicit shape growth. -/
theorem rootsAfterGrowthReplay (mask : flags.Contents heap bits)
    (source : values.Contents prior data) (growth : prior.ShapeExtends heap) :
    (Masked.lookup_args flags i (values, fallback)).Rooted heap := by
  arena_launch

/-- Check each omission directly from the original observations. -/
theorem checkPremisesReplay
    (cap : FunctionCapacity Masked.program Masked.lookupId w depth limit)
    (arena : ArenaRep placement cursor limit heap entry)
    (mask : flags.Contents heap bits) (source : values.Contents prior data)
    (growth : prior.ShapeExtends heap)
    (hb : bits.size < 2 ^ w) (hd : data.size < 2 ^ w)
    (hi : i < 2 ^ w) (hf : fallback < 2 ^ w) :
    FunctionArenaLaunch Masked.program Masked.lookupId depth limit placement
      (Masked.lookup_args flags i (values, fallback)) heap cursor entry := by
  fail_if_success
    clear cap
    arena_launch
    done
  fail_if_success
    fail_if_success
      clear cap
      arena_launch
      guard_target = FunctionCapacity Masked.program Masked.lookupId w depth limit
      guard_goal_nums 1
  fail_if_success
    clear arena
    arena_launch
    done
  fail_if_success
    fail_if_success
      clear arena
      arena_launch
      guard_target = ArenaRep placement cursor limit heap entry
      guard_goal_nums 1
  fail_if_success
    clear hf
    arena_launch
    done
  fail_if_success
    fail_if_success
      clear hf
      arena_launch
      guard_target = fallback < 2 ^ w
      guard_goal_nums 1
  fail_if_success
    clear growth
    arena_launch
    done
  fail_if_success
    fail_if_success
      clear growth
      arena_launch
      guard_target = values.Rooted heap
      guard_goal_nums 1
  arena_launch

#print axioms launchReplay
#print axioms rootsAfterGrowthReplay
#print axioms checkPremisesReplay

end LaunchInputs

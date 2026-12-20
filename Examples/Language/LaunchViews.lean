/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Language.Syntax
import Complexity.Computability.Ram.Compiler.Language.ArgumentTactic
import Complexity.Computability.Ram.Compiler.Language.Heap.ViewRange
import Complexity.Computability.Ram.Compiler.Language.LaunchTactic

/-!
# Launching a conditional copy between borrowed views

The source has known contents and the destination only has a valid extent.
Both offsets are arbitrary and the views may overlap. The host bounds the
read by its array size and the write by the destination length. Launch
checks the argument words. It does not establish the effect of a write.
-/

namespace Complexity.Language.Examples.LaunchViews

open Ram.LanguageCompiler

source_program Transfer where
  def copyIf (xs : Buffer Nat) (ys : Buffer Nat) (i : Nat) (j : Nat)
      (threshold : Nat) : Nat := do
    let value ← xs.get i
    if value < threshold then
      ys.set j value
    return value

variable {w depth limit i j threshold : Nat} {placement : Nat → Ram.Word w}
    {entry : Ram.Source.State w} {heap prior : Heap}
    {xs ys : Buffer .nat} {data : Array Nat}

/-- With explicit length evidence, argument arithmetic handles both indices. -/
theorem launch_arguments
    (capacity : FunctionCapacity Transfer.program Transfer.copyIfId w depth limit)
    (memory : HeapRep placement limit heap entry)
    (source : xs.Contents heap data) (destination : ys.Valid heap)
    (readable : i < data.size) (writable : j < ys.length) (fits : threshold < 2 ^ w) :
    FunctionLaunch Transfer.program Transfer.copyIfId depth limit placement
      (Transfer.copyIf_args xs ys i j threshold) heap entry := by
  refine ⟨capacity, ?_, memory⟩
  have := memory.view_length_lt source.valid capacity
  have := memory.view_length_lt destination capacity
  have := source.size_eq
  ram_arguments

/-- The same launch directly from the two observations and the caller's bounds. -/
theorem launch
    (capacity : FunctionCapacity Transfer.program Transfer.copyIfId w depth limit)
    (memory : HeapRep placement limit heap entry)
    (source : xs.Contents heap data) (destination : ys.Valid heap)
    (readable : i < data.size) (writable : j < ys.length) (fits : threshold < 2 ^ w) :
    FunctionLaunch Transfer.program Transfer.copyIfId depth limit placement
      (Transfer.copyIf_args xs ys i j threshold) heap entry := by
  ram_launch capacity, memory

-- A stale observation alone cannot bound either current descriptor.
example
    (capacity : FunctionCapacity Transfer.program Transfer.copyIfId w depth limit)
    (memory : HeapRep placement limit heap entry)
    (_oldSource : xs.Contents prior data) (_oldDestination : ys.Valid prior)
    (source : xs.Contents heap data) (destination : ys.Valid heap)
    (readable : i < data.size) (writable : j < ys.length) (fits : threshold < 2 ^ w) :
    FunctionLaunch Transfer.program Transfer.copyIfId depth limit placement
      (Transfer.copyIf_args xs ys i j threshold) heap entry := by
  fail_if_success
    clear source
    ram_launch capacity, memory
    done
  fail_if_success
    clear destination
    ram_launch capacity, memory
    done
  fail_if_success
    clear fits
    ram_launch capacity, memory
    done
  ram_launch capacity, memory

-- Supply only the indexed bounds. Resume the remaining scalar goal by hand.
example {k : Nat} {reads writes levels : Nat → Nat}
    (capacity : FunctionCapacity Transfer.program Transfer.copyIfId w depth limit)
    (memory : HeapRep placement limit heap entry)
    (source : xs.Contents heap data) (destination : ys.Valid heap)
    (readable : ∀ r, reads r < data.size) (writable : ∀ r, writes r < ys.length)
    (fits : ∀ r, levels r < 2 ^ w) :
    FunctionLaunch Transfer.program Transfer.copyIfId depth limit placement
      (Transfer.copyIf_args xs ys (reads k) (writes k) (levels k)) heap entry := by
  ram_launch capacity, memory using [readable k, writable k]
  guard_target = levels k < 2 ^ w
  exact fits k

-- Two nonzero offsets in one object. No separation is needed for word fit.
-- The second goal must remain untouched even though its proof is available.
example {obj a b m n k : Nat} {levels : Nat → Nat}
    (capacity : FunctionCapacity Transfer.program Transfer.copyIfId w depth limit)
    (memory : HeapRep placement limit heap entry)
    (source : (⟨obj, a + 1, m⟩ : Buffer .nat).Contents heap data)
    (destination : (⟨obj, b + 1, n⟩ : Buffer .nat).Valid heap)
    (readable : i < data.size) (writable : j < n) (fits : ∀ r, levels r < 2 ^ w) :
    FunctionLaunch Transfer.program Transfer.copyIfId depth limit placement
      (Transfer.copyIf_args ⟨obj, a + 1, m⟩ ⟨obj, b + 1, n⟩ i j (levels k)) heap entry ∧
    i < data.size := by
  constructor
  ram_launch capacity, memory using [fits k]
  guard_target = i < data.size
  exact readable

end Complexity.Language.Examples.LaunchViews

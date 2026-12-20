/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Computability.Ram.Compiler.Language.Arena.ReadBound
import Complexity.Language.Tactic.Observations

/-!
# A bounded read after an overlapping update and a separate log write

The update may reach the observed cell through another view. The log can
contain arbitrary words, so its separation matters even for a single read.
-/

open Complexity.Language

namespace SelectedEvidence

/-- The initial array and its element invariant at the observed view. -/
structure Snapshot (h : Heap) (xs : Buffer .nat) (limit : Nat) where
  values : Array Nat
  contents : xs.Contents h values
  small : ∀ i (hi : i < values.size), values[i] < limit

/-- A successful update with a bounded replacement. -/
structure Patch (h mid : Heap) (dst : Buffer .nat) (j x limit : Nat) : Prop where
  written : h.write dst j x = .ok mid
  small : x < limit

/-- A log store followed by a read from the observed view. -/
def LogRead (mid last : Heap) (log xs : Buffer .nat) (k tag i v : Nat) : Prop :=
  mid.write log k tag = .ok last ∧ last.read xs i = .ok v

variable {h mid last : Heap} {xs dst log : Buffer .nat} {limit i j k x tag v : Nat}

/-- Both a hit on the patch and a miss preserve the range. -/
theorem loaded_lt (entry : Snapshot h xs limit) (patch : Patch h mid dst j x limit)
    (tail : LogRead mid last log xs k tag i v) (sep : log.Disjoint xs) : v < limit := by
  with_observations [entry, patch, tail] => read_bound

-- Without separation the log itself could supply the result.
example (entry : Snapshot h xs limit) (patch : Patch h mid dst j x limit)
    (tail : LogRead mid last log xs k tag i v) : log.Disjoint xs → v < limit := by
  fail_if_success
    have : v < limit := by
      with_observations [entry, patch, tail] => read_bound
  intro sep
  with_observations [entry, patch, tail] => read_bound

-- The patch can hit even when the log cannot.
example (entry : Snapshot h xs limit) (written : h.write dst j x = .ok mid)
    (tail : LogRead mid last log xs k tag i v) (sep : log.Disjoint xs) : x < limit → v < limit := by
  fail_if_success
    have : v < limit := by
      with_observations [entry, tail] => read_bound
  intro small
  with_observations [entry, tail] => read_bound

end SelectedEvidence

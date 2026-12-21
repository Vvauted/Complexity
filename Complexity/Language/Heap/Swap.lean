/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Language.Heap

/-!
# Swapping two cells of a borrowed buffer

Both values are saved from the initial array. The second write starts at the
heap produced by the first, even when the two indices coincide.
-/

namespace Complexity.Language.Buffer.Contents

variable {τ : CellTy} {xs : Buffer τ} {h : Heap} {a : Array (CellValue τ)} {i j : Nat}

/-- Recover the swapped array and the frame for disjoint views from two writes. -/
theorem swap_of_writes (seen : xs.Contents h a) (hi : i < a.size) (hj : j < a.size)
    {m f : Heap} (first : h.write xs i a[j] = .ok m) (second : m.write xs j a[i] = .ok f) :
    xs.Contents f (a.swap i j hi hj) ∧ xs.PreservesOutside h f :=
  ⟨(seen.write first).write second,
    PreservesOutside.trans (PreservesOutside.write first) (PreservesOutside.write second)⟩

/-- Two valid indices admit an in-place swap with both actual write equations. -/
theorem swap_exists (seen : xs.Contents h a) (hi : i < a.size) (hj : j < a.size) :
    ∃ m f, h.write xs i a[j] = .ok m ∧ m.write xs j a[i] = .ok f ∧
      xs.Contents f (a.swap i j hi hj) ∧ xs.PreservesOutside h f := by
  obtain ⟨m, first, middle⟩ := seen.write_exists hi a[j]
  obtain ⟨f, second, _⟩ := middle.write_exists (index := j)
    (by simpa only [Array.size_set] using hj) a[i]
  exact ⟨m, f, first, second, seen.swap_of_writes hi hj first second⟩

end Complexity.Language.Buffer.Contents

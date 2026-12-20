/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Computability.Ram.Compiler.Language.Arena.ReadBound

/-!
# A read range inside a larger word range

The buffer contains indices into one half of a reservation. A successful
read gives an index below the half size. Use the capacity of the entire
reservation to prove the loaded value fits in a word.
-/

namespace Examples.Language.ReadBoundIsolation

open Complexity.Language

variable {heap : Heap} {xs : Buffer .nat} {i v limit w : Nat}
  (loaded : heap.read xs i = .ok v)
  (indices : ∀ j x, heap.read xs j = .ok x → x < limit)
  (room : limit + limit ≤ 2 ^ w)

include loaded indices room

/-- Keep an unrelated goal open while the first goal uses arithmetic on a read. -/
theorem word_and (P : Prop) (keep : P) : v < 2 ^ w ∧ P := by
  constructor
  read_bound
  exact keep

/-- Each premise matters. A failed search must leave the fallback its capacity proof. -/
theorem word_fallback : v < 2 ^ w := by
  fail_if_success (clear loaded; read_bound)
  fail_if_success (clear indices; read_bound)
  fail_if_success (clear room; read_bound)
  have h : v < limit := indices i v loaded
  omega

end Examples.Language.ReadBoundIsolation

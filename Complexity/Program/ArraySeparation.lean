/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Program.ArrayInput

/-!
# Two arrays in a packed input

The leading array is appended after the tail is represented.
Its view is disjoint from the next array, even when their contents
coincide. No indices or object numbers enter this separation proof.
-/

namespace Complexity.Program.Input

universe u
variable {β : Type u} [Input β] [PrefixClosed β]

/-- Read off separation at the public tuple interface. -/
theorem arrayPair_disjoint (xs ys : Array Nat) (tail : β) :
    (args (xs, ys, tail)).head.Disjoint (args (xs, ys, tail)).tail.head :=
  arrayBuffer_disjoint .nat (heap (ys, tail)) xs (arrayBuffer_rooted .nat (heap tail) ys)

end Complexity.Program.Input

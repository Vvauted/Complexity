/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Computability.Ram.Compiler.Language.Program.Headroom

/-!
# When does an input increment fit?

For a natural array followed by other arguments, pass the admitted width
directly to `arrayPrefix_succ_lt`. The canonical layout includes all the
array values in the width calculation. This works even at overhead zero.
The traversal still needs its invariant to connect later reads to these
initial values.
-/

namespace ComplexityDocs.Verification.Headroom

open Complexity.Language Complexity.Program

example {xs : Array Nat} {flag : Bool} {w : Nat}
    (admitted : width 0 (xs, flag) ≤ w) :
    ∀ i (hi : i < xs.size), xs[i] + 1 < 2 ^ w :=
  arrayPrefix_succ_lt admitted

/-!
For an arbitrary registered layout, the raw words need not enumerate the
heap cells. Overhead at least one supplies an extra bit beyond the width
where all reads already fit. Both observations must concern the same input
heap. They can refer to distinct buffers or even to the same cell.
-/

variable {α : Type} [Input α] [RamInput α] {x : α} {w : Nat}
    {xs ys : Buffer .nat} {i j v z : Nat}

example (admitted : width 1 x ≤ w) (read : (Input.heap x).read xs i = .ok v) :
    v + 1 < 2 ^ w :=
  RamInput.read_succ_lt le_rfl admitted read

example (admitted : width 2 x ≤ w)
    (left : (Input.heap x).read xs i = .ok v)
    (right : (Input.heap x).read ys j = .ok z) : v + z < 2 ^ w :=
  RamInput.read_add_lt (by decide) admitted left right

example (admitted : width 1 x ≤ w) (read : (Input.heap x).read xs i = .ok v) :
    2 * v < 2 ^ w := by
  rw [two_mul]
  exact RamInput.read_add_lt le_rfl admitted read read

/-!
A read at the base width still yields an ordinary word bound. Applying
the generic increment rule here would require an unavailable overhead
proof. The largest word witnesses why the ordinary bound alone cannot
justify either an increment or doubling at positive width.
-/

example (admitted : width 0 x ≤ w) (read : (Input.heap x).read xs i = .ok v) :
    v < 2 ^ w := by
  fail_if_success have := RamInput.read_succ_lt (by decide) admitted read
  exact RamInput.read_fits x admitted read

example (positive : 0 < w) :
    ∃ n : Nat, n < 2 ^ w ∧ ¬ n + 1 < 2 ^ w ∧ ¬ n + n < 2 ^ w := by
  have := Nat.one_lt_two_pow positive.ne'
  exact ⟨2 ^ w - 1, by omega⟩

end ComplexityDocs.Verification.Headroom

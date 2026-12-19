/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Computability.Ram.Compiler.Language.Program.WordHeadroom

/-!
# Incrementing the output of a capped traversal

[Initial read bounds](ComplexityDocs/Verification/Headroom.html)

For input `(a, c, d)`, the first pass increments each cell and clips it
at `c`. The second pass increments again before applying its own limit
`d`. Use `arrayPrefix_succ_lt` for the first pass. For the second, reuse
the original width and the first pass's cap. The caller still needs the
first pass's contents theorem to identify the array on the middle heap.
-/

namespace ComplexityDocs.Verification.WordHeadroom

open Complexity.Program

example {a : Array Nat} {c d overhead w : Nat}
    (admitted : width overhead (a, c, d) ≤ w) : c + 1 < 2 ^ w :=
  arrayPrefix_head_succ_lt admitted

example {a : Array Nat} {c d w : Nat} (admitted : width 0 (a, c, d) ≤ w) :
    let after := a.map (fun x => min (x + 1) c)
    ∀ i (hi : i < after.size), after[i] + 1 < 2 ^ w := by
  exact map_succ_lt_of_le (arrayPrefix_head_succ_lt admitted) (fun _ _ => Nat.min_le_right _ _)

/-!
Even with an admitted input and a limit that has room, an unrestricted
map can produce the largest representable word. Its increment overflows.
-/

example {w : Nat} (admitted : width 0 (#[0], 0, 0) ≤ w) :
    let after := #[0].map (fun _ => 2 ^ w - 1)
    have hi : 0 < after.size := by simp [after]
    0 + 1 < 2 ^ w ∧ after[0]'hi < 2 ^ w ∧ ¬ after[0]'hi + 1 < 2 ^ w := by
  have room := arrayPrefix_head_succ_lt admitted
  simp only [Array.getElem_map]
  omega

end ComplexityDocs.Verification.WordHeadroom

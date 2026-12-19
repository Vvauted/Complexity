/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Language.Heap.Frame

/-!
# Successful buffer accesses in realization proofs

After `ram_source_realize`, use `buffer_access` for the existential read or
write goal. Both operations use a successful read at the same heap, view and
index. A current `Buffer.Contents` and an in-bounds index supply this read.
Use `buffer_access using loaded` to select a read and reuse it after a call
whose postcondition identifies the returned heap with the original heap.
For a natural-number read the actual result must also fit the word.
-/

namespace Ram.LanguageCompiler.Tactic

open Complexity.Language

private theorem readWitness {xs : Buffer .nat} {heap : Heap} {i value : Nat}
    {fits : Nat → Prop}
    (loaded : heap.read xs i = .ok value) (range : fits value) :
    ∃ v : Nat, heap.read xs i = .ok v ∧ fits v :=
  ⟨value, loaded, range⟩

private theorem readOfHeapEq {kind : CellTy} {xs : Buffer kind} {heap current : Heap}
    {i : Nat} {value : CellValue kind} (loaded : heap.read xs i = .ok value)
    (same : current = heap) : current.read xs i = .ok value :=
  same.symm ▸ loaded

/-- Close a natural-number read or a scalar write goal using observations and linear
arithmetic. With `buffer_access using loaded`, the selected equation
`loaded : heap.read xs i = .ok value` must describe the same view and index.
A different current heap requires `current = heap` or `P ∧ current = heap`.
Descriptor, index and stored-value word ranges remain separate goals. -/
syntax "buffer_access" (" using " term:max)? : tactic

macro_rules
  | `(tactic| buffer_access $[using $loaded]?) => do
    let checkRange ← `(tactic| all_goals first | assumption | (try dsimp only [CellValue]); omega)
    let access ← `(tactic| first | apply readWitness | apply Heap.write_exists_of_read)
    if let some loaded := loaded then
      `(tactic| solve
        | $access:tactic
          apply readOfHeapEq $loaded
          · first | rfl | assumption | apply And.right; assumption
          $checkRange:tactic)
    else
      `(tactic| solve
        | $access:tactic
          first
          | assumption; $checkRange:tactic
          | apply Buffer.Contents.read
            · assumption
            · first | assumption | omega
            $checkRange:tactic)

end Ram.LanguageCompiler.Tactic

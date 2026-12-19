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
For a natural-number read the actual result must also fit the word.
-/

namespace Ram.LanguageCompiler.Tactic

open Complexity.Language

private theorem readWitness {xs : Buffer .nat} {heap : Heap} {i value : Nat}
    {fits : Nat → Prop}
    (loaded : heap.read xs i = .ok value) (range : fits value) :
    ∃ v : Nat, heap.read xs i = .ok v ∧ fits v :=
  ⟨value, loaded, range⟩

/-- Close a natural-number read or a scalar write goal using observations and linear
arithmetic. Descriptor, index and stored-value word ranges remain separate goals. -/
macro "buffer_access" : tactic => do
  let checkRange ← `(tactic| all_goals first | assumption | (try dsimp only [CellValue]); omega)
  `(tactic| solve
    | (first | apply readWitness | apply Heap.write_exists_of_read)
      first
      | assumption; $checkRange:tactic
      | apply Buffer.Contents.read
        · assumption
        · first | assumption | omega
        $checkRange:tactic)

end Ram.LanguageCompiler.Tactic

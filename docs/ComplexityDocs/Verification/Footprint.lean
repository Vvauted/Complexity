/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Computability.Ram.Compiler.Language.Arena.Space.Automation
import Complexity.Computability.Ram.Compiler.Language.Program.Space
import Complexity.Computability.Ram.Compiler.Language.Session.Regions

/-!
# Bounding physical addresses with a common cover

Import `Complexity.Computability.Ram.Compiler.Language.Arena.Space.Automation`.
Use `ram_footprint [facts]` on an inclusion. To bound a cardinality or
`Ram.spaceWords`, add `within` and the address set you want to charge.
The facts can be subset proofs or real execution prefixes. Ordinary arithmetic
hypotheses such as a cursor bound stay in the context. Each branch can
use each supplied fact once. The tactic adds the sizes of the intervals
in the cover. Put a shared interval in that cover only once.

## Two phases with one stack base

At a cut after `m` transitions, `first` identifies the actual state where
the next `n` transitions begin. The two phases can reuse stack words because
both intervals start at `base`. The gap between heap and stack costs nothing.
-/

namespace ComplexityDocs.Verification.Footprint

open Ram

variable {w : Nat}

example {code : Code} {start middle finish : State w} {m n cursor H base f g : Nat}
    (first : Exec code m start middle)
    (second : Exec code n middle finish) (halted : finish.status = .halted)
    (reserved : cursor ≤ H)
    (left : heapAccesses code m start ⊆ addressInterval w 0 H ∪ addressInterval w base f)
    (right : heapAccesses code n middle ⊆ addressInterval w 0 H ∪ addressInterval w base g) :
    SpaceBound code (m + n) start finish (initialSegment w cursor) (H + max f g) := by
  refine ⟨first.trans second, halted, ?_⟩
  ram_footprint [first, left, right] within
    addressInterval w 0 H ∪ addressInterval w base (max f g)

/-!
## An arbitrary shared set

The cover can also be a finite set with no interval structure. An already
resident address stays in the footprint even if neither phase touches it.
-/

example {seen seed recent shared : Finset (Word w)}
    (previous : seen ⊆ seed ∪ shared) (now : recent ⊆ shared) :
    (seen ∪ recent).card ≤ seed.card + shared.card := by
  ram_footprint [previous, now] within seed ∪ shared

/-!
## From an address cap to a memory frame

Use `subset_initialSegment_of_lt` to turn a pointwise bound into an
inclusion. Every write is an access. A cover of the accesses therefore
also gives a frame for the final memory. The converse fails for a load.
The [repeated load example](##Examples.Language.Footprint) proves an exact
one-word footprint for arbitrarily many passes at a fixed width.
-/

example {code : Code} {start finish : State w} {n limit : Nat} {a : Word w}
    (run : Exec code n start finish)
    (below : ∀ address ∈ heapAccesses code n start, address.toNat < limit)
    (outside : a ∉ initialSegment w limit) : finish.mem a = start.mem a := by
  refine run.mem_eq_of_writes_subset ?_ outside
  ram_footprint [subset_initialSegment_of_lt below]

/-!
## A compiled program

`InRegions` records containment for an actual arena execution. Its
`accesses` field includes the high stack. The preloaded input needs its
own bound, here `reserved`. The second bound allows a caller to use a uniform
frame count. No instruction budget is required.
-/

open Complexity.Program Ram.LanguageCompiler

example {α β : Type} [Input α] [Output β] [RamInput α]
    {program : Complexity.Program α β} {x : α} {depth H frames : Nat}
    (run : program.Execution x w depth) (regions : run.InRegions H)
    (reserved : RamInput.cursor x ≤ H) (stack : depth + 1 ≤ frames) :
    run.spaceWords ≤ H + frames * ABI.frameSize (programControl program.source) := by
  ram_footprint [regions.accesses] within
    addressInterval w 0 H ∪ addressInterval w (ArrayFunction.heapLimit w)
      (frames * ABI.frameSize (programControl program.source))

end ComplexityDocs.Verification.Footprint

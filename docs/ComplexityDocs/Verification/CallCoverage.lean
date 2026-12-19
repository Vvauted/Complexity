/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Examples.Language.MixedTable

/-!
# Which calls need a word-range proof?

At a call, `RangePreserving` checks the arguments and continuation. The
returned local inherits its range from the callee. To justify that step,
`RangeClosedAt` requires a set containing the entry, a range proof for
each member and a proof that every direct call stays in the set.

Consider three-bit words. Slot 0 returns 8 and slot 1 copies its input.
Slot 2 calls both in sequence, passing the copy to slot 0. Slot 3 has
the same dangerous call in an unreachable branch. Slot 4 calls itself.
-/

namespace ComplexityDocs.Verification.CallCoverage

open Complexity.Language Ram.LanguageCompiler

private abbrev unary : Signature := ⟨[.nat], .nat⟩
private abbrev table := [unary, unary, unary, unary, unary]

abbrev wide : Fin table.length := ⟨0, by decide⟩
abbrev copy : Fin table.length := ⟨1, by decide⟩
abbrev chain : Fin table.length := ⟨2, by decide⟩
abbrev branch : Fin table.length := ⟨3, by decide⟩
abbrev cycle : Fin table.length := ⟨4, by decide⟩

/-- Each call passes the newest local and binds its result at the head. -/
def program : Program table where
  body
    | ⟨0, _⟩ => .ret (.nat 8)
    | ⟨1, _⟩ => .ret (.var .here)
    | ⟨2, _⟩ => .call copy (.cons (.var .here) .nil)
        (.call wide (.cons (.var .here) .nil) (.ret (.var .here)))
    | ⟨3, _⟩ => .ite (.bool true) (.ret (.var .here))
        (.call wide (.cons (.var .here) .nil) (.ret (.var .here)))
    | ⟨4, _⟩ => .call cycle (.cons (.var .here) .nil) (.ret (.var .here))

/-! ## A fitting argument can produce an out-of-range result

Both callers pass the local check. For slot 2 the source semantics actually
returns 8 on input 7. This exhibits the missing word bound before compilation.
-/

theorem continuation_local : RangePreserving 3 (program.body chain) :=
  ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩, trivial⟩

theorem branch_local : RangePreserving 3 (program.body branch) :=
  ⟨(by decide : 1 < 2 ^ 3), trivial, ⟨trivial, trivial⟩, trivial⟩

theorem overflow (heap : Heap) :
    let input := Env.cons (τ := .nat) 7 Env.empty
    EnvFits 3 input ∧
      Exec program (program.body chain) ⟨input, heap⟩ ⟨input, heap⟩ (.returned (8 : Nat)) ∧
      ¬ ValueFits 3 (τ := .nat) 8 := by
  refine ⟨EnvFits.cons (τ := .nat) (EnvFits.empty 3) 7 (by decide : 7 < 2 ^ 3),
    ?_, (by decide : ¬ 8 < 2 ^ 3)⟩
  exact .callReturn (program := program) (fn := copy) (args := .cons (.var .here) .nil)
    (continuation := .call wide (.cons (.var .here) .nil) (.ret (.var .here)))
    (.ret (.var .here) _)
    (.callReturn (program := program) (fn := wide) (args := .cons (.var .here) .nil)
      (continuation := .ret (.var .here)) (.ret (.nat 8) _) (.ret (.var .here) _))

/-! ## Closing the cover

Even including the first callee leaves a missing edge. Any closed cover
of slot 2 must include slot 0. Static coverage also visits both branches
of slot 3, so a rejection alone does not establish overflow.
-/

theorem missing_callee : ¬ (program.body chain).CallsWithin (fun i => i = chain ∨ i = copy) := by
  intro calls
  exact (by decide : ¬ ((0 : Fin 5) = 2 ∨ (0 : Fin 5) = 1)) calls.2.1

private theorem too_large : ¬ RangePreserving 3 (program.body wide) := by
  change ¬ 8 < 2 ^ 3
  decide

theorem continuation_rejected : ¬ RangeClosedAt 3 program chain := by
  rintro ⟨_, entry, check⟩
  exact too_large (check wide (check chain entry).2.2.1).1

theorem branch_rejected : ¬ RangeClosedAt 3 program branch := by
  rintro ⟨_, entry, check⟩
  exact too_large (check wide (check branch entry).2.2.1).1

/-! ## Cycles are allowed

The singleton containing slot 4 covers its own call and excludes slot 0.
Realization still requires a successful source execution. Closure supplies
neither termination nor a bound on the stack.
-/

theorem self_closed : RangeClosedAt 3 program cycle := by
  refine ⟨fun i => i = cycle, rfl, ?_⟩
  rintro i rfl
  exact ⟨⟨⟨trivial, trivial⟩, trivial⟩, rfl, trivial⟩

/-! ## Inferred covers

`ram_source_ranges_at` follows concrete slot indices from the entry.
It constructs a finite list and proves membership, range preservation
and call closure. An unsupported reachable statement or an unproved
literal bound stops the check. At width four even the literal 8 fits.
-/

example : RangeClosedAt 3 program copy := by ram_source_ranges_at
example : RangeClosedAt 3 program cycle := by ram_source_ranges_at
example : RangeClosedAt 4 program chain := by ram_source_ranges_at

example : True := by
  fail_if_success have : RangeClosedAt 3 program wide := by ram_source_ranges_at
  fail_if_success have : RangeClosedAt 3 program chain := by ram_source_ranges_at
  fail_if_success have : RangeClosedAt 3 program branch := by ram_source_ranges_at
  trivial

/-! ## Use a budget in a mixed table

The optional lookup has two nested helpers and an unrelated successor.
`MixedTable.queryProgram_correct` proves that only the enabled branch
needs a valid array index. Its resource proof reuses that execution,
including the read. The author supplies the bound on the input cursor.
There is no need to enumerate callees or reconstruct a smaller program.

For physical launches use `budget.execute_covered` or
`budget.execute_arena_covered`. The full-table forms still accept
existing certificates. All routes keep the original code and its layout.
-/

open Complexity.Language.Examples.MixedTable

example (w : Nat) : RangeClosedAt w Ops.program Ops.queryId := by ram_source_ranges_at

example : queryProgram.TimeSpaceOParsed some legal (fun _ => 1) (fun x => x.1.size) :=
  query_resources

end ComplexityDocs.Verification.CallCoverage

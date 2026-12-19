import Examples.Language.BorrowedWrite

/-!
# Pricing buffer operations and calls together

Use `ram_source_fragment_cost` to traverse direct buffer operations as well as
calls. A single certificate can cover several occurrences of the same callee.
Use `via` for an import. The optional `at index using specification` has the
same meaning as in `ram_source_arena_cost`.

These bounds apply to ready executions. Index safety, termination and the
contents observed through overlapping buffers require separate proofs.
-/

namespace Complexity.Language.Examples.BorrowedWrite.FragmentCalls

open Ram.LanguageCompiler

source_program Client importing Implementation where
  def clear (xs : Buffer Nat) (i : Nat) : Unit := do
    xs.set i 0
    return

  def copyTwice (xs : Buffer Nat) (ys : Buffer Nat) (i : Nat) : Unit := do
    let v ← xs.get i
    Implementation.put ys 0 v
    Implementation.put ys 1 v
    return

  def move (xs : Buffer Nat) (ys : Buffer Nat) (i : Nat) : Unit := do
    let v ← xs.get i
    clear xs i
    ys.set i v
    return

  def copyFirst (xs : Buffer Nat) (ys : Buffer Nat) : Unit := do
    let v ← xs.get 0
    Implementation.put ys 0 v
    return

private def clearCost : ArenaPrice Client.program Client.clearId 0 := by
  ram_source_fragment_cost

/-- The caller pays for both imported writes, including both call frames. -/
def copyTwiceCost : ArenaPrice Client.program Client.copyTwiceId 1 := by
  fail_if_success solve | ram_source_fragment_cost
  fail_if_success ram_source_fragment_cost [clearCost.callee]
  fail_if_success solve | ram_source_arena_cost [
    putCost.callee via Client.imports.Implementation.embedding]
  ram_source_fragment_cost [putCost.callee via Client.imports.Implementation.embedding]

/-- Local calls need no embedding. The continuation writes to the reached heap. -/
def moveCost : ArenaPrice Client.program Client.moveId 1 := by
  ram_source_fragment_cost [clearCost.callee]

-- A successful read supplies the payload. The destination still needs a cell.
example (xs ys : Buffer .nat) (heap : Heap) (a : Array Nat)
    (seen : ys.Contents heap a) (valid : 0 < a.size) :
    { bound : Nat // ∀ w limit, StmtArenaCostBound Client.program w limit 1
      (Client.program.body Client.copyFirstId) ⟨Client.copyFirst_args xs ys, heap⟩ bound } := by
  fail_if_success solve
    | clear valid
      ram_source_fragment_cost [putCost.callee at (Implementation.put_args ys 0 _)
        using (put_total a) via Client.imports.Implementation.embedding]
      all_goals trivial
  ram_source_fragment_cost [putCost.callee at (Implementation.put_args ys 0 _)
    using (put_total a) via Client.imports.Implementation.embedding]
  all_goals trivial

end Complexity.Language.Examples.BorrowedWrite.FragmentCalls

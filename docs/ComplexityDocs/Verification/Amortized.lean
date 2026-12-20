/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Examples.Ram.AmortizedClear
import Complexity.Computability.Ram.Compiler.Local.Measured.Deterministic
import Complexity.Analysis.AmortizedTactic

/-!
# Pay for a clear with credit saved by pushes

The [stack program](##Examples.Ram.AmortizedClear) reads a Boolean command,
pushes a cell or clears every live cell, then decrements the command count.
We sum the compiler-derived steps of consecutive loop bodies. The surrounding
loop tests and jumps are outside this sum.

Use units of two steps. The branch bounds share four steps, and reading the
command and decrementing the counter cost another five. A push uses three
more units and saves five for clearing the new cell. A clear spends the
saved units and needs no new variable charge.

Give `amortized_bound` the measured inequality, the credit at each boundary
and the charge for each command. For each command, prove that its variable
units and remaining credit fit within its charge and incoming credit. Keeping
the final credit lets a later batch use it.
-/

namespace ComplexityDocs.Verification.Amortized

open Ram.Source Ram.Examples.AmortizedClear Finset

variable {w H depth m : Nat}

def height (s : State w) : Nat := (s.regs 1).toNat

def units (push : Bool) (s : State w) : Nat := if push then 3 else 5 * height s

def charge (push : Bool) : Nat := if push then 8 else 0

/-- Both bounds and changes of height refer to the given executions. -/
theorem body_steps (hw : 0 < w) (fits : H < 2 ^ w) (s : Nat → State w)
    (cmd : Nat → Bool) (steps : Nat → Nat)
    (ready : ∀ i, i < m → ∃ rest, (s i).input = encode (cmd i :: rest) ∧
      ((s i).regs 0).toNat = rest.length + 1 ∧ height (s i) < H ∧
      Prefix H (height (s i)) (s i).mem)
    (runs : ∀ i, i < m → LocalMeasuredExec 3 [] H depth body (steps i) (s i) (s (i + 1))) :
    (∑ i ∈ range m, steps i) + 2 * (5 * height (s m)) ≤
      2 * ((∑ i ∈ range m, charge (cmd i)) + m * 2 + 5 * height (s 0)) + m * 5 := by
  have one : ∀ i, i < m → steps i ≤ 2 * (units (cmd i) (s i) + 2) + 5 ∧
      height (s (i + 1)) = advance (cmd i) (height (s i)) := by
    intro i hi
    obtain ⟨rest, input, count, top, heap⟩ := ready i hi
    obtain ⟨_, _, run, post, cost⟩ :=
      body_contract (depth := depth) hw fits (cmd i) rest (s i) input count top heap (s i) rfl
    obtain ⟨rfl, rfl⟩ := run.deterministic (runs i hi)
    refine ⟨?_, post.height⟩
    cases hb : cmd i <;> simp [units, height, hb] at cost ⊢ <;> omega
  have costs : ∀ i, i < m → steps i ≤ 2 * (units (cmd i) (s i) + 2) + 5 :=
    fun i hi => (one i hi).1
  amortized_bound using costs potential (fun i => 5 * height (s i))
    charges (fun i => charge (cmd i))
  intro i hi
  simp only [Nat.cast_id, (one i hi).2]
  cases cmd i <;> simp [advance, units, charge]
  omega

end ComplexityDocs.Verification.Amortized

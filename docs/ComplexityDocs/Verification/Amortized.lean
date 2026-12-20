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

Give `amortized_bound` two proofs about the same command. The measured
cost includes both fixed allowances. The local inequality pays for the
variable units and the new credit with the command charge and the old
credit. Keeping the final credit lets a later batch use it.
-/

namespace ComplexityDocs.Verification.Amortized

open Ram.Source Ram.Examples.AmortizedClear Finset

variable {w H depth m : Nat}

def height (s : State w) : Nat := (s.regs 1).toNat

def units (push : Bool) (s : State w) : Nat := if push then 3 else 5 * height s

def charge (push : Bool) : Nat := if push then 8 else 0

variable (hw : 0 < w) (fits : H < 2 ^ w) (s : Nat → State w)
    (cmd : Nat → Bool) (steps : Nat → Nat)
    (ready : ∀ i, i < m → ∃ rest, (s i).input = encode (cmd i :: rest) ∧
      ((s i).regs 0).toNat = rest.length + 1 ∧ height (s i) < H ∧
      Prefix H (height (s i)) (s i).mem)
    (runs : ∀ i, i < m → LocalMeasuredExec 3 [] H depth body (steps i) (s i) (s (i + 1)))

include hw fits ready runs

/-- Determinism identifies both the cost and the new stack height with the recorded run. -/
theorem body_bounds :
    (∀ i, i < m → steps i ≤ 2 * (units (cmd i) (s i) + 2) + 5) ∧
    (∀ i, i < m → units (cmd i) (s i) + 5 * height (s (i + 1)) ≤
      charge (cmd i) + 5 * height (s i)) := by
  simp only [← forall_and]
  intro i hi
  obtain ⟨rest, input, count, top, heap⟩ := ready i hi
  obtain ⟨_, _, run, post, cost⟩ :=
    body_contract (depth := depth) hw fits (cmd i) rest (s i) input count top heap (s i) rfl
  obtain ⟨rfl, rfl⟩ := run.deterministic (runs i hi)
  have update : height (s (i + 1)) = advance (cmd i) (height (s i)) := post.height
  rw [update]
  cases hb : cmd i <;> simp [advance, units, charge, height, hb] at cost ⊢ <;> omega

/-!
## Transfer one command

Pair the measured cost at `i` with the credit inequality at `i`. The
inequality at `i + 1` describes a different command and entry state.
The two fixed allowances contribute `2 * 2 + 5 = 9` steps. Each live
cell carries `2 * 5 = 10` steps of credit.

Keep both sides of the credit inequality additive over `Nat`. Dropping
the outgoing credit loses the next boundary. Even a proved natural
difference cannot use the driver's ordered group subtraction rule.
-/

theorem body_step (i : Nat) (hi : i < m) :
    steps i + 10 * height (s (i + 1)) ≤
      9 + 2 * charge (cmd i) + 10 * height (s i) := by
  obtain ⟨costs, localBound⟩ := body_bounds hw fits s cmd steps ready runs
  have noCredit : units (cmd i) (s i) ≤ charge (cmd i) + 5 * height (s i) :=
    (Nat.le_add_right _ _).trans (localBound i hi)
  fail_if_success amortized_bound using (costs i hi) with noCredit
  have difference : units (cmd i) (s i) + 5 * height (s (i + 1)) - 5 * height (s i) ≤
      charge (cmd i) := by
    have := localBound i hi
    omega
  fail_if_success amortized_bound using (costs i hi) with difference
  amortized_bound using (costs i hi) with (localBound i hi)

/-!
## Sum a history

Pass the two families without specializing them. The credit at the end
of command `i` must match the credit at the start of command `i + 1`.
The first attempt omits the five setup steps for reading and
counter maintenance on every command.
-/

theorem body_steps :
    (∑ i ∈ range m, steps i) + 2 * (5 * height (s m)) ≤
      2 * ((∑ i ∈ range m, charge (cmd i)) + m * 2 + 5 * height (s 0)) + m * 5 := by
  obtain ⟨costs, localBound⟩ := body_bounds hw fits s cmd steps ready runs
  fail_if_success
    have : (∑ i ∈ range m, steps i) + 2 * (5 * height (s m)) ≤
        2 * ((∑ i ∈ range m, charge (cmd i)) + m * 2 + 5 * height (s 0)) := by
      amortized_bound using costs with localBound
  amortized_bound using costs with localBound

/-!
## Stop at a certified boundary

`through hk` uses the first `k` measurements of a history of length
`m`. The endpoint must be `s k`. The two fixed allowances can be
written as `9 * k` and the scale can appear on either side of a product.
-/

theorem body_prefix {k : Nat} (hk : k ≤ m) :
    (∑ i ∈ range k, steps i) + 10 * height (s k) ≤
      9 * k + 10 * height (s 0) + (∑ i ∈ range k, charge (cmd i)) * 2 := by
  obtain ⟨costs, localBound⟩ := body_bounds hw fits s cmd steps ready runs
  fail_if_success amortized_bound using costs with localBound
  amortized_bound using costs with localBound through hk

-- An empty prefix keeps the starting credit and consumes no command.
example :
    (∑ i ∈ range 0, steps i) + 10 * height (s 0) ≤
      10 * height (s 0) + 2 * (∑ i ∈ range 0, charge (cmd i)) := by
  obtain ⟨costs, localBound⟩ := body_bounds hw fits s cmd steps ready runs
  amortized_bound using costs with localBound through (Nat.zero_le m)

/-!
## Give the potential and charges explicitly

This form leaves the local inequality as a goal. Reuse the same proof
here, or prove it inline when the height update is already in scope.
The total again collects the fixed costs in one term.
-/

example :
    (∑ i ∈ range m, steps i) + 2 * (5 * height (s m)) ≤
      9 * m + 10 * height (s 0) + (∑ i ∈ range m, charge (cmd i)) * 2 := by
  obtain ⟨costs, localBound⟩ := body_bounds hw fits s cmd steps ready runs
  amortized_bound using costs potential (fun i => 5 * height (s i))
    charges (fun i => charge (cmd i))
  exact localBound

end ComplexityDocs.Verification.Amortized

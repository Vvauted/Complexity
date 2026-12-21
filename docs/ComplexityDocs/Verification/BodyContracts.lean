/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Language.Syntax
import Complexity.Language.Verification.CallBody
import Complexity.Computability.Ram.Compiler.Language.Arena.CallBound
import Complexity.Computability.Ram.Compiler.Language.Arena.Measured.Allocation
import Complexity.Computability.Ram.Compiler.Language.Arena.Measured.Buffer
import Complexity.Computability.Ram.Compiler.Language.Arena.Measured.CallBody
import Complexity.Language.Heap.Swap
import Complexity.Language.Heap.Observation
import Complexity.Data.Array.PermOn
import Complexity.Data.Array.PermProperty

/-!
# From a body proof to a call

[Source induction](ComplexityDocs/Verification/SourceInduction.html) ·
[Measured calls](ComplexityDocs/Verification/MeasuredCalls.html) ·
[Overlapping views](ComplexityDocs/Verification/ExchangeViews.html)

Choose the rule by the evidence you already have.

* A recursive hypothesis proves `TotalWP` for the body at these arguments
  and this heap. Use `TotalWP.call_of_body` directly after proving descent.
* A reusable `FunctionTotal` covers a domain of inputs. Use `TotalWP.call`
  and establish its precondition at the call site.
* An `ArenaReturnsWith` proof also records the final cursor and a core
  bound. Use `ArenaMeasured.call_of_body` with the argument word ranges.

Induction on a successful execution alone does not establish termination.
The source proofs below need no budget. Their result alone gives no price.
-/

namespace ComplexityDocs.Verification.BodyContracts

open Complexity.Language Ram.LanguageCompiler

source_program Cell where
  def pack (x : Nat) : Buffer Nat := do
    let xs ← Buffer.alloc 1 x
    return xs

  def recover (x : Nat) : Nat := do
    let xs ← pack x
    let y ← xs.get 0
    return y

variable {x : Nat} {h : Heap}

private def packed (x : Nat) (xs : Buffer .nat) (f : Heap) : Prop :=
  xs.length = 1 ∧ f.read xs 0 = .ok x

/-!
## One entry or a whole domain

Here the two lines proving `body` could instead be an induction hypothesis.
The continuation reads from the heap returned alongside the buffer.
-/

example : TotalWP Cell.program Cell.recoverBody (fun _ => False)
    (fun v _ => v = x) ⟨Cell.recover_args x, h⟩ := by
  have body : TotalWP Cell.program Cell.packBody (fun _ => False)
      (fun xs s => packed x xs s.heap) ⟨Cell.pack_args x, h⟩ := by
    refine (TotalWP.alloc_iff _ _ _).mpr ?_
    exact (TotalWP.ret_iff _).mpr ⟨rfl, h.read_alloc (τ := .nat) x Nat.zero_lt_one⟩
  refine TotalWP.call_of_body (post := packed x) body ?_
  rintro xs f ⟨_, loaded⟩
  fail_if_success have : h.read xs 0 = .ok x := loaded
  refine TotalWP.read loaded ?_
  exact (TotalWP.ret_iff _).mpr rfl

example (contract : FunctionTotal Cell.program Cell.packId (fun _ _ => True)
    (fun args _ => packed args.head)) :
    TotalWP Cell.program Cell.recoverBody (fun _ => False)
      (fun v _ => v = x) ⟨Cell.recover_args x, h⟩ := by
  refine TotalWP.call contract trivial ?_
  intro xs f result
  refine TotalWP.read result.2 ?_
  exact (TotalWP.ret_iff _).mpr rfl

/-!
## Charge the same return

The allocation advances the cursor by one word. Its body costs at most
`14 * 1 + 18 + 6` steps, including the buffer return. The caller receives
the actual core count `k`. The two initialization steps go inside `callCost`,
and the read and scalar return follow it. Only the call consumes a level
of nesting. These are body charges, before launching the outer function.
-/

example {w limit cursor : Nat} (positive : 0 < w) (small : x < 2 ^ w)
    (room : cursor + 1 ≤ limit) :
    ArenaReturnsWith Cell.program w limit 1 Cell.recoverBody ⟨Cell.recover_args x, h⟩
      cursor (cursor + 1) (callCost Cell.program Cell.packId (38 + 2) + (readCodeSize + 4))
      (fun v _ => v = x) := by
  have one := Nat.one_lt_two_pow positive.ne'
  have body : ArenaReturnsWith Cell.program w limit 0 Cell.packBody ⟨Cell.pack_args x, h⟩
      cursor (cursor + 1) 38 (packed x) := by
    refine ArenaMeasured.alloc small room ?_
    exact ArenaMeasured.ret one
      ⟨_, rfl, rfl, le_rfl, rfl, h.read_alloc (τ := .nat) x Nat.zero_lt_one⟩
  have args : EnvFits w (Cell.pack_args x) :=
    EnvFits.cons (τ := .nat) (EnvFits.empty w) x small
  fail_if_success refine ArenaMeasured.call_of_body (after := cursor) args body ?_
  refine ArenaMeasured.call_of_body args body ?_
  rintro xs f k paid ⟨len, loaded⟩
  have fits : xs.length < 2 ^ w := len.trans_lt one
  refine ArenaMeasured.read loaded fits (Nat.two_pow_pos w) small ?_
  fail_if_success
    exact ArenaMeasured.ret small ⟨x + 1, rfl, rfl, callCost_add_le paid le_rfl, rfl⟩
  exact ArenaMeasured.ret small ⟨x, rfl, rfl, callCost_add_le paid le_rfl, rfl⟩

/-!
## Keep a read bound across a swap

Save both values before writing. `swap_exists` supplies both write equations
and the frame, even for equal indices. `PermOn.swap` also records which
prefix and suffix stay fixed. Its `preserves` transports the word bound,
so a later successful read needs no search for the old index.
-/

variable {xs ys : Buffer .nat} {a b : Array Nat} {i j w : Nat}

example (seen : xs.Contents h a) (other : ys.Contents h b)
    (small : ∀ n (hn : n < a.size), a[n] < 2 ^ w)
    {lo hi : Nat} (li : lo ≤ i) (iu : i < hi) (lj : lo ≤ j) (ju : j < hi) :
    hi ≤ a.size → xs.Disjoint ys →
    ∃ f c, xs.Contents f c ∧ a.PermOn c lo hi ∧ ys.Contents f b ∧
      ∀ n v, f.read xs n = .ok v → v < 2 ^ w := by
  fail_if_success have : j < a.size := by omega
  intro bound
  have left := iu.trans_le bound
  have right := ju.trans_le bound
  obtain ⟨m, f, first, second, now, frame⟩ := seen.swap_exists left right
  fail_if_success have : h.write xs j a[i] = .ok f := second
  fail_if_success have : ys.Contents f b := frame.contents (by assumption) other
  intro separated
  have perm := Array.PermOn.swap left right li iu lj ju
  have bounded := perm.preserves (P := fun v => v < 2 ^ w) small
  exact ⟨f, _, now, perm, frame.contents separated other,
    now.read_forall (P := fun v => v < 2 ^ w) bounded⟩

/-!
If the contract already gives a whole-array permutation, use
`Array.Perm.forall_getElem` directly. For a single known position use
`seen.read_property hi fact` instead.
-/

example (seen : xs.Contents h b) (perm : a.Perm b) (P : Nat → Prop)
    (known : ∀ n (hn : n < a.size), P a[n]) :
    ∀ n v, h.read xs n = .ok v → P v :=
  seen.read_forall (perm.forall_getElem known)

end ComplexityDocs.Verification.BodyContracts

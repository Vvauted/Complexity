/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Examples.Language.CellTransform
import Examples.Language.BitOverwrite

/-!
# Reusing array observations while proving a source contract

After `apply eval_of_triple` and the generated body equation,
`mvcgen_views` runs the usual `mvcgen` rules. It tries to supply
each array and its index proof at the heap in the goal. A write
exposes its real equation, new contents and a `Buffer.CellUpdate`.
The frame can then describe any other view, including overlapping
ones. Nothing installs a global rule for later proofs.

Use `mvcgen_views [select]` with a local specification such as
`have select := Ops.cap_spec cap_total`. The [capped cell](##Examples.Language.CellTransform)
uses the helper result and unchanged-heap equation. The
[Boolean copy](##Examples.Language.BitOverwrite) separately proves
the readback for equal and distinct indices. Both retain their own
functional postconditions and resource certificates.
-/

namespace ComplexityDocs.Verification.ViewProofs

open Complexity.Language

/-! ## A read needs a current observation and a bound

`view_access` handles a single read or write obligation. It can use
the array size before a store, since an in-bounds store does not alter
the size. A different heap or a different index needs separate evidence.
-/

section

variable (xs ys : Buffer .bool) (h old : Heap) (a b : Array Bool) (i j : Nat)

example (hi : i < a.size) (updated : xs.Contents h (a.set i true hi))
    (_stale : xs.Contents old a) (_other : ys.Contents h b) (_hj : j < b.size) :
    ∃ c : Array Bool, ∃ hc : i < c.size, xs.Contents h c ∧ c[i] = true := by
  fail_if_success
    have : ∃ c : Array Bool, ∃ hc : i < c.size, xs.Contents h c ∧ c[i] = a[i] := by
      view_access
      simp
  view_access
  simp

example (K : (c : Array Bool) → i < c.size → Prop)
    (ok : ∀ hi : i < a.size, K a hi) :
    xs.Contents h a → i < xs.length →
      ∃ c : Array Bool, ∃ hc : i < c.size, xs.Contents h c ∧ K c hc := by
  intro _ _
  view_access
  rename_i seen hi
  exact ok (by rw [seen.size_eq]; exact hi)

example (_stale : xs.Contents old a) (hi : i < a.size) (facts : xs.Contents h a ∧ True) :
    ∃ c : Array Bool, ∃ _hc : i < c.size, xs.Contents h c ∧ True := by
  fail_if_success view_access
  exact ⟨a, hi, facts.1, trivial⟩

example (seen : xs.Contents h a) (_hj : j < a.size) (facts : i < a.size ∧ True) :
    ∃ c : Array Bool, ∃ _hc : i < c.size, xs.Contents h c ∧ True := by
  fail_if_success view_access
  exact ⟨a, facts.1, seen, trivial⟩

end

/-! ## A helper needs an actual heap equation

`view_pure_call` consumes a proved precondition and instantiates the
continuation at the return value and heap in the contract. A helper
that only specifies its return value leaves its heap effect open.
-/

example (h : Heap) (P : Prop) (ready : P) (K : Nat → Heap → Prop) (ok : K 4 h) :
    P ∧ ∀ (v : Nat) (finish : Heap), v = 4 → finish = h → K v finish := by
  view_pure_call
  exact ok

example (h : Heap) (P : Prop) (packed : P ∧ True) :
    P ∧ ∀ (v : Nat) (finish : Heap), v = 4 → finish = h → True := by
  fail_if_success view_pure_call
  exact ⟨packed.1, fun _ _ _ _ => trivial⟩

example (K : Nat → Heap → Prop) (stable : ∀ h, K 4 h) :
    True ∧ ∀ (v : Nat) (finish : Heap), v = 4 → K v finish := by
  fail_if_success view_pure_call
  exact ⟨trivial, fun _ h eq => eq.symm ▸ stable h⟩

end ComplexityDocs.Verification.ViewProofs

/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Computability.Ram.Compiler.Language.Arena.PathTactic
import Complexity.Language.Tactic.Observations

/-!
# Expose a chain invariant before checking a path

Start with `exposed`. Unfold the input coordinates, then put both `arena_path`
and `all_goals grind` inside `with_observations [c] =>`. This exposes the
immediate proof fields of `c` to the walk and its remaining goals. Select a
nested record explicitly if its fields matter. Here `grind` combines the
successful read equations with closure and containment of live indices.
Inactive cells need no bound.

`PathReady` gives fixed-cursor readiness for any supplied successful execution.
It proves neither success nor termination and gives no cost or result theorem.
Both loads here precede mutation. A prior write on another path cannot be
assumed, and an intervening write through an alias may change a later read.
Use the actual write equations and prove preservation or account for a hit
before reusing an entry observation. An unchanged handle or cursor gives no
final-heap equality. The return uses a saved local, so it needs no such equality.
-/

open Complexity.Language Ram.LanguageCompiler
namespace ComplexityDocs.Verification.PathEvidence

/-- Read `j = xs[i]` and `k = xs[j]`. Return the sentinel if `j = k`.
Otherwise set `xs[i] = k`, isolate `j` with `xs[j] = j`, and return `k`. -/
def splice : Stmt [] [.buffer .nat, .nat] .nat :=
  .read (.var .here) (.var (.there .here)) <|
  .read (.var (.there .here)) (.var .here) <|
  .letPrim (.eq (.var (.there .here)) (.var .here)) <|
  .ite (.var .here) (.ret (.var (.there (.there .here)))) <|
  .seq (.write (.var (.there (.there (.there .here))))
    (.var (.there (.there (.there (.there .here))))) (.var (.there .here))) <|
  .seq (.write (.var (.there (.there (.there .here))))
    (.var (.there (.there .here))) (.var (.there (.there .here)))) <|
  .ret (.var (.there .here))

/-- Successful links from live positions stay live and never go backwards. -/
structure Chain (h : Heap) (xs : Buffer .nat) (i : Nat) (live : Nat → Prop) : Prop where
  start : live i
  inside : ∀ {a}, live a → a < xs.length
  step : ∀ {a b : Nat}, live a → h.read xs a = .ok b → live b ∧ a ≤ b

variable (p : Program []) (w limit depth cursor : Nat) (h : Heap) (xs : Buffer .nat)
  (i : Nat) (live : Nat → Prop)

/-- Bind the view and starting index at the given heap. -/
def entry : State [.buffer .nat, .nat] :=
  ⟨.cons xs (.cons i .empty), h⟩

/-- Destructure the invariant separately at each remaining goal. -/
theorem late (c : Chain h xs i live) (len : xs.length < 2 ^ w) :
    PathReady p w limit depth splice (entry h xs i) cursor := by
  unfold entry
  arena_path
  all_goals
    obtain ⟨start, inside, step⟩ := c
    grind

/-- Name both range proofs at their reads so the suffix can reuse them.
The second step also reuses membership of the first link. -/
theorem early (c : Chain h xs i live) (len : xs.length < 2 ^ w) :
    PathReady p w limit depth splice (entry h xs i) cursor := by
  unfold entry
  apply PathReady.read
  · exact len
  intro j hj
  have lj := (c.step c.start hj).1
  have firstFits := lt_trans (c.inside lj) len
  refine ⟨firstFits, ?_⟩
  apply PathReady.read
  · exact len
  intro k hk
  have lk := (c.step lj hk).1
  have small := lt_trans (c.inside lk) len
  refine ⟨small, ?_⟩
  arena_path

/-- Expose the record once. The first two blocks check that the solver still
needs the view's word bound and containment of live indices, respectively. -/
theorem exposed (c : Chain h xs i live) (len : xs.length < 2 ^ w) :
    PathReady p w limit depth splice (entry h xs i) cursor := by
  unfold entry
  fail_if_success
    clear len
    with_observations [c] =>
      arena_path
      all_goals grind
  fail_if_success
    obtain ⟨start, inside, step⟩ := c
    clear inside
    arena_path
    all_goals grind
  with_observations [c] =>
    arena_path
    all_goals grind

/-- Explicit projections give the same facts to the final solver. -/
theorem projected (c : Chain h xs i live) (len : xs.length < 2 ^ w) :
    PathReady p w limit depth splice (entry h xs i) cursor := by
  unfold entry
  have start := c.start
  have inside := @c.inside
  have step := @c.step
  arena_path
  all_goals grind

/-!
The three automatic walks leave five word checks for the final solver, one
for `j` and four for the same `k` at load, comparison, store and return.
The second successful read already bounds its index `j` in the continuation.
The manual `early` proof closes the suffix with `arena_path` alone, at the
price of applying both read rules and deriving both bounds by hand.
-/

/-!
## Follow links after a store to another view

For a dense table, every link points inside the mathematical array.
The first load selects the index of the second. At entry `arena_path`
takes `a.size = xs.length` from the visible `xs.Contents h a`. Supply
`a.size < 2 ^ w` for the descriptor and a separate bound on the links.

Here the path starts at `next`. The size still describes the same view,
but the payload bounds depend on what the store could have changed.
Separation lets the read proof follow both loads back to `h`, even
when the two views share an object. Without separation the replacement
itself could exceed the word range.
-/

/-- Check the existing two-load path on the heap reached by a disjoint write. -/
private theorem afterStore {a : Array Nat} {other : Buffer .nat} {next : Heap} {j v : Nat}
    (seen : xs.Contents h a) (room : a.size < 2 ^ w)
    (links : ∀ k (hk : k < a.size), a[k] < a.size)
    (write : h.write other j v = .ok next) (apart : other.Disjoint xs) :
    PathReady p w limit depth splice (entry next xs i) cursor := by
  unfold entry
  fail_if_success (clear seen; arena_path; done)
  fail_if_success (clear room; arena_path; done)
  fail_if_success (clear links; arena_path; done)
  fail_if_success (clear apart; arena_path; done)
  arena_path

end ComplexityDocs.Verification.PathEvidence

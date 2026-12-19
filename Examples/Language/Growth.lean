/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Analysis.Asymptotics.Logarithm
import Complexity.Computability.Ram.Compiler.Language.Program.Asymptotics

/-!
# Comparing arithmetic envelopes

The growth comparisons below use the same arithmetic for ordinary functions
and for the invocation overhead of a compiled program.
-/

namespace Complexity.Examples.Growth

open Asymptotics Filter

-- Both operands depend on the size. The lower-order terms and fixed setup
-- need no supplied linear or constant bounds at this filter.
example (c : ℕ) :
    (fun n : ℕ => ((max ((n + 3) * (2 * n + 1)) (n ^ 2 + c) + n : ℕ) : ℝ))
      =O[atTop] (fun n => (n : ℝ) ^ 2) := by
  growth_bound

example :
    (fun n : ℕ => (n : ℝ) ^ 2 * ((n : ℝ) + 1) ^ 3 + 7 * (n : ℝ) ^ 4)
      =O[atTop] (fun n => ((n ^ 5 : ℕ) : ℝ)) := by
  growth_bound

example (f g : ℕ → ℕ) :
    (fun n => ((f n + g n + 1 : ℕ) : ℝ))
      =O[atTop] (fun n => max (f n : ℝ) (g n : ℝ) + 1) := by
  growth_bound

-- A supplied comparison can also connect a product to an opaque target.
example {α : Type*} {l : Filter α} (f g u v t : α → ℝ)
    (hfg : f =O[l] g) (huv : u =O[l] v) (ht : (fun x => g x * v x) =O[l] t) :
    (fun x => (3 * f x) * u x) =O[l] t := by
  growth_bound

-- Pointwise notation and symbolic exponents work over an arbitrary filter.
example {α : Type*} {l : Filter α} (f g u v : α → ℝ) (k : ℕ)
    (hfg : f =O[l] g) (huv : u =O[l] v) :
    ((f * u + u * f) ^ k) =O[l] ((g * v) ^ k) := by
  growth_bound

-- Only the unmatched factor remains. Its target is fixed by the product.
example (f g u v : ℕ → ℝ) (hfg : f =O[atTop] g) (hu : ∀ n, ‖u n‖ ≤ v n) :
    (f * u) =O[atTop] (g * v) := by
  fail_if_success (growth_bound; done)
  growth_bound
  change u =O[atTop] v
  exact IsBigO.of_norm_le hu

-- Choose unequal exponents from the local bounds.
example (f g : ℕ → ℝ)
    (hf : f =O[atTop] (fun n => (n : ℝ) ^ 2))
    (hg : g =O[atTop] (fun n => (n : ℝ) ^ 3)) :
    (fun n => f n * g n) =O[atTop] (fun n => (n : ℝ) ^ 5) := by
  growth_bound

example : (fun x : ℝ => x ^ 2 + x + 1) =O[atTop] (fun x => 3 * (x * x)) := by
  growth_bound

private theorem one_log :
    (fun _ : ℕ => (1 : ℝ)) =O[atTop] (fun n => (Nat.log2 n : ℝ)) := by
  simpa only [Nat.cast_one] using
    (isBigO_log2_of_le_clog (T := fun _ => 1) (a := 0) (b := 1) (by simp))

-- The two factors have different targets and occur in reverse order.
example (rows visits : ℕ → ℕ)
    (hr : (fun n => (rows n : ℝ)) =O[atTop] (fun n => (n : ℝ)))
    (hv : (fun n => (visits n : ℝ)) =O[atTop] (fun n => (Nat.log2 n : ℝ))) :
    (fun n => ((visits n * rows n + 4 * rows n + 6 : ℕ) : ℝ))
      =O[atTop] (fun n => (n : ℝ) * Nat.log2 n) := by
  growth_bound [one_log]

example {α β : Type*} [Program.Input α] [Program.Output β] (p : Program α β)
    (work : ℕ → ℕ) (hw : (fun n => (work n : ℝ)) =O[atTop] (fun n => (n : ℝ))) :
    (fun n => (p.invocationBound ((n + 1) * work n + 9) : ℝ))
      =O[atTop] (fun n => (n : ℝ) ^ 2) := by
  program_time_asymptotics []

-- A zero target does not absorb setup. A zero cost still needs no assumption.
example : (fun _ : ℕ => (0 : ℝ)) =O[atTop] (fun _ => (0 : ℝ)) := by
  fail_if_success
    have : (fun _ : ℕ => (4 : ℝ)) =O[atTop] (fun _ => (0 : ℝ)) := by
      growth_bound
  growth_bound

-- One factor cannot pay for a second varying factor, even with a cycle.
example (f g : ℕ → ℝ) (hfg : f =O[atTop] g) (_hgf : g =O[atTop] f) :
    (fun n => f n * f n) =O[atTop] (fun n => g n ^ 2) := by
  fail_if_success
    have : (fun n => f n * f n) =O[atTop] g := by growth_bound
  growth_bound

-- Projection from a sum on the right must account for cancellation.
example (f : ℕ → ℝ) :
    f =O[atTop] (fun n => f n * (1 : ℝ)) := by
  fail_if_success
    have : f =O[atTop] (fun n => f n + -f n) := by growth_bound
  growth_bound

-- Restricting the filter to zero invalidates the atTop comparison.
example : (fun n : ℕ => (n : ℝ)) =O[pure 0] (fun n => (n : ℝ)) := by
  fail_if_success
    have : (fun _ : ℕ => (1 : ℝ)) =O[pure 0] (fun n => (n : ℝ)) := by
      program_time_asymptotics []
  growth_bound

end Complexity.Examples.Growth

import Complexity.Computability.Ram.Compiler.Language.Arena.Measured.FramedCall
import Examples.Language.MapContract
import Complexity.Language.Heap.Automation
import Complexity.Computability.Ram.Compiler.Language.Arena.Measured.Resume

/-!
# Alternating updates to two disjoint views

The third call consumes the first result across a write to the second view.
The returned view must still contain the second result after the third call.
-/

namespace Complexity.Language.Examples.Traversal

open Ram.LanguageCompiler

source_program Alternating importing Implementation where
  def adjust (xs : Buffer Nat) (ys : Buffer Nat) (p : Nat) (q : Nat) : Buffer Nat := do
    Implementation.boundedMap xs p
    Implementation.boundedMap ys q
    Implementation.boundedMap xs q
    return ys

namespace Alternating

/-- Contents after one pass. -/
def updated (cap : Nat) (a : Array Nat) := a.map fun n => min (n + 1) cap

variable {xs ys : Buffer .nat} {a b : Array Nat} {heap : Heap}

/-- Both observations hold together on the heap of the returned view. -/
theorem adjust_eval (p q : Nat) (left : xs.Contents heap a) (right : ys.Contents heap b)
    (sep : xs.Disjoint ys) :
    ∃ finish, adjust xs ys p q heap = Part.some (.ok ys, finish) ∧
      xs.Contents finish (updated q (updated p a)) ∧ ys.Contents finish (updated q b) := by
  obtain ⟨h₁, first, x₁, f₁⟩ := boundedMap_eval_frame xs p left
  obtain ⟨h₂, second, y₂, f₂⟩ := boundedMap_eval_frame ys q (f₁.contents sep right)
  obtain ⟨h₃, third, x₃, f₃⟩ := boundedMap_eval_frame xs q (f₂.contents sep.symm x₁)
  refine ⟨h₃, ?_, x₃, f₃.contents sep y₂⟩
  rw [adjust_eq]
  simp only [ExceptT.bind, ExceptT.bindCont, ExceptT.pure, ExceptT.mk,
    Bind.bind, Pure.pure, StateT.bind, StateT.pure, first, second, third, Part.bind_some]

/-- One imported traversal including normal sequencing. -/
def passPrice (n : Nat) : Nat :=
  callCost program (imports.Implementation.map.toFun Implementation.boundedMapId)
    (boundedMapBodyBound n) + 2

/-- Bound for the body with both passes over the first view charged. -/
def price (m n : Nat) : Nat :=
  passPrice m + (passPrice n + (passPrice m + (2 * fieldCount (.buffer .nat) + 2)))

section

variable {p q w : Nat} (limit cursor : Nat) (positive : 0 < w)
    (left : xs.Contents heap a) (right : ys.Contents heap b) (sep : xs.Disjoint ys)
    (xl : xs.length < 2 ^ w) (yl : ys.length < 2 ^ w) (hp : p < 2 ^ w) (hq : q < 2 ^ w)
    (incA : ∀ i (h : i < a.size), a[i] + 1 < 2 ^ w)
    (incB : ∀ i (h : i < b.size), b[i] + 1 < 2 ^ w)
    (again : ∀ i (h : i < (updated p a).size), (updated p a)[i] + 1 < 2 ^ w)

include positive left right sep xl yl hp hq incA incB again

/-- Explicit transport through each intervening call. -/
theorem manual :
    ArenaReturns program w limit 2 adjustBody ⟨adjust_args xs ys p q, heap⟩
      cursor cursor (price a.size b.size) := by
  unfold price
  have same : (updated p a).size = a.size := Array.size_map
  nth_rw 2 [← same]
  unfold passPrice
  arena_invoke_fixed contract (mapContract positive a incA) via imports.Implementation.embedding
  intro v₁ h₁ post₁ fits₁
  have y₁ : ys.Contents h₁ b := Buffer.PreservesOutside.contents post₁.2 sep right
  arena_invoke_fixed contract (mapContract positive b incB) via imports.Implementation.embedding
  intro v₂ h₂ post₂ fits₂
  have x₂ : xs.Contents h₂ (updated p a) :=
    Buffer.PreservesOutside.contents post₂.2 sep.symm post₁.1
  arena_invoke_fixed contract (mapContract positive (updated p a) again)
    via imports.Implementation.embedding
  intro v₃ h₃ post₃ fits₃
  arena_return_step

/-- Frame search discharges the three input predicates of each later call. -/
theorem framed :
    ArenaReturns program w limit 2 adjustBody ⟨adjust_args xs ys p q, heap⟩
      cursor cursor (price a.size b.size) := by
  unfold price
  have same : (updated p a).size = a.size := Array.size_map
  nth_rw 2 [← same]
  unfold passPrice
  arena_invoke_fixed contract (mapContract positive a incA) via imports.Implementation.embedding
  arena_resume as v₁ h₁ post₁ fits₁
  arena_invoke_fixed contract (mapContract positive b incB) via imports.Implementation.embedding
  all_goals try heap_frame using [post₁]
  arena_resume as v₂ h₂ post₂ fits₂
  arena_invoke_fixed contract (mapContract positive (updated p a) again)
    via imports.Implementation.embedding
  all_goals try heap_frame using [post₁, post₂]
  arena_resume

/-- The same price with automatic invocation and resumption. -/
theorem replay :
    ArenaReturns program w limit 2 adjustBody ⟨adjust_args xs ys p q, heap⟩
      cursor cursor (price a.size b.size) := by
  unfold price
  have same : (updated p a).size = a.size := Array.size_map
  nth_rw 2 [← same]
  unfold passPrice
  arena_call contract (mapContract positive a incA) via imports.Implementation.embedding
  arena_call contract (mapContract positive b incB) via imports.Implementation.embedding
  arena_call contract (mapContract positive (updated p a) again)
    via imports.Implementation.embedding

end

-- A frame alone cannot transport another view without separation.
example {finish : Heap} (frame : xs.PreservesOutside heap finish)
    (right : ys.Contents heap b) (sep : xs.Disjoint ys) : ys.Contents finish b := by
  fail_if_success (clear sep; heap_frame)
  heap_frame

-- The first increment fits two bits, but the next one overflows before clipping.
example : (∀ i (h : i < (#[2] : Array Nat).size), (#[2] : Array Nat)[i] + 1 < 2 ^ 2) ∧
    ¬ (∀ i (h : i < (updated 3 #[2]).size), (updated 3 #[2])[i] + 1 < 2 ^ 2) := by
  constructor
  · intro i h
    have : i = 0 := by simp at h; omega
    subst i
    simp
  · intro fits
    have bad := fits 0 (by simp [updated])
    simp [updated] at bad

end Alternating
end Complexity.Language.Examples.Traversal

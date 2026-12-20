import Complexity.Language.Syntax
import Complexity.Computability.Ram.Compiler.Language.WorkDepthTactic

/-!
# Work and call depth of a trailing run

A buffer read decides whether a recursive call actually occurs. The length
of the matching suffix of the given prefix controls both resource bounds.
-/

namespace WorkDepth

open Complexity.Language Ram.LanguageCompiler

source_program Trailing where
  def count (xs : Buffer Nat) (key : Nat) (len : Nat) : Nat := do
    if len = 0 then
      return 0
    else
      let i := len - 1
      let value ← xs.get i
      if value = key then
        let n ← count xs key i
        return n + 1
      else
        return 0

open Trailing

/-- Number of matching cells ending at the prefix boundary. -/
def run (values : Array Nat) (key : Nat) : Nat → Nat
  | 0 => 0
  | i + 1 => if values[i]? = some key then run values key i + 1 else 0

/-- One stopping comparison, plus the nonterminal work per matching cell. -/
def core (hits : Nat) : Nat :=
  hits * (callCost program countId 0 + 36) + 29

/-- The recursive argument is the actual prefix length on this view. -/
abbrev input (values : Array Nat) (key len : Nat) :=
  count_onArgs fun xs target n heap =>
    target = key ∧ n = len ∧ xs.Contents heap values ∧ n ≤ values.size

variable (values : Array Nat) (key len : Nat)

/-- Total evaluation is independent of work and depth. -/
theorem count_eval (xs : Buffer .nat) (heap : Heap) (seen : xs.Contents heap values)
    (fits : len ≤ values.size) :
    count xs key len heap = Part.some (.ok (run values key len), heap) := by
  induction len with
  | zero => rw [count_eq]; rfl
  | succ i ih =>
    have hi : i < values.size := fits
    rw [count_eq, run, Array.getElem?_eq_getElem hi]
    by_cases hit : values[i] = key <;>
      simp [source_eval, Nat.sub_eq, seen.read hi, hit, ih (Nat.le_of_lt hi)]

/-- Work includes the function wrapper. Depth only counts internal calls. -/
theorem bounds :
    FunctionWorkDepth program countId (input values key len)
      (fun _ _ => core (run values key len) + 2) (fun _ _ => run values key len) := by
  induction len <;> ram_source_bounds_intro (xs target n) <;>
    rintro heap ⟨hk, hn, seen, fits⟩ <;>
    simp only [Env.tail_cons, Env.head_cons] at hk hn seen fits <;>
    subst target n
  case zero =>
    ram_source_bounds_step
    · rw [run]
      decide
    · simp [run]
  case succ i ih =>
    have hi : i < values.size := fits
    have read : heap.read xs (i + 1 - 1) = .ok values[i] := seen.read hi
    rw [run, Array.getElem?_eq_getElem hi]
    rcases eq_or_ne values[i] key with hit | hit
    · ram_source_bounds_step using [ih]
      · exact ⟨rfl, seen, Nat.le_of_lt hi⟩
      · rw [callCost_eq_add]
        conv_lhs => pattern fieldCount _; change 1
        simp [hit, core, Nat.add_mul, primCodeSize, readCodeSize]
        omega
      · simp [hit]
    · ram_source_bounds_step
      · simp only [Option.some.injEq, if_neg hit]
        decide
      · simp [hit]

end WorkDepth

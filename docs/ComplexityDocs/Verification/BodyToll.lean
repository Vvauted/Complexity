/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Language.Syntax
import Complexity.Language.Eval.Replay
import Complexity.Computability.Ram.Compiler.Language.Arena.Measured.BodyToll
import Complexity.Computability.Ram.Compiler.Language.Arena.Measured.MeasureCalls
import Complexity.Computability.Ram.Compiler.Language.FunctionPrice

/-!
# A local price for filling a prefix

[Measuring calls](ComplexityDocs/Verification/MeasuredCalls.html)

`fill xs n v` paints the first `n` cells from right to left. Each nonempty
step calls `put` to write the last cell. Its return value becomes the
length of the next prefix. The recursive call sees the updated heap.

Use `body_toll%` to compute a candidate local charge from this program.
Prove a bound by measuring the actual calls and paying for each smaller
prefix by induction.
-/

namespace ComplexityDocs.Verification.BodyToll

open Complexity.Language Ram.LanguageCompiler

source_program Paint where
  def put (xs : Buffer Nat) (i : Nat) (v : Nat) : Nat := do
    xs.set i v
    return i

  def fill (xs : Buffer Nat) (n : Nat) (v : Nat) : Nat := do
    if n == 0 then
      return 0
    else
      let i ← put xs (n - 1) v
      let result ← fill xs i v
      return result

open Paint

variable {w limit cursor i n v : Nat} {xs : Buffer .nat} {h next : Heap} {a : Array Nat}

/-!
## Prove the effect first

The helper returns the index it wrote. At the next step, the smaller
prefix is painted in the array with that cell already changed. Outside
the prefix each old value survives. The frame also protects observations
outside the view, including disjoint views of the same object.
-/

theorem put_eval (written : h.write xs i v = .ok next) :
    put xs i v h = Part.some (.ok i, next) := by
  source_replay put_eq

theorem fill_eval (seen : xs.Contents h a) (inside : n ≤ a.size) (v : Nat) :
    ∃ finish, fill xs n v h = Part.some (.ok 0, finish) ∧ xs.PreservesOutside h finish ∧
      ∀ j (hj : j < a.size), finish.read xs j = .ok (if j < n then v else a[j]) := by
  induction n generalizing h a with
  | zero =>
    refine ⟨h, ?_, Buffer.PreservesOutside.refl _ _, ?_⟩
    · source_replay fill_eq
    · intro j hj
      exact seen.read hj
  | succ i ih =>
    obtain ⟨mid, written, updated⟩ := seen.write_exists (show i < a.size from inside) v
    obtain ⟨finish, run, frame, cells⟩ := ih updated (by simp; omega)
    have step := put_eval written
    refine ⟨finish, ?_, ?_, ?_⟩
    · source_replay fill_eq
    · heap_frame
    · intro j hj
      rw [cells j (by simpa using hj)]
      by_cases same : i = j
      · subst j
        simp
      · simp only [Array.getElem_set_ne (show i < a.size from inside) hj same]
        simp only [show j < i + 1 ↔ j < i by omega]

/-!
## Price the store

For a body without calls, give just the program and its function index.
The resulting natural number still needs a proof. Here the successful
write fixes the next heap. The buffer length, stored value and returned
index must fit the word width.
-/

def putPrice : Nat := body_toll% Paint.program Paint.putId

theorem putMeasured (written : h.write xs i v = .ok next)
    (fits : xs.length < 2 ^ w) (small : v < 2 ^ w) (index : i < 2 ^ w) :
    ArenaReturns Paint.program w limit 0 putBody ⟨put_args xs i v, h⟩ cursor cursor putPrice := by
  arena_measure

-- The complete function price also includes flag initialization.
example : putPrice + 2 = (function_cost% Paint.program Paint.putId).val := rfl

/-!
## Infer the coefficient

Give each helper slot its measurement. Its body charge must be fixed
across the arguments that remain open. The test uses the larger of the
two branch charges. Both calls pay for invocation and initialization.
Only the recursive body work is deferred to the induction hypothesis.
-/

def toll : Nat := body_toll% Paint.program Paint.fillId using [(Paint.putId, putMeasured)]

-- The recursive body has a special role. Its helper still needs a measurement.
#guard_msgs (drop info) in
#check_failure (body_toll% Paint.program Paint.fillId)

#guard_msgs (drop info) in
#check_failure (body_toll% Paint.program Paint.fillId using
  [(Paint.putId, putMeasured), (Paint.fillId, putMeasured)])

/-!
## Pay for the child on the updated heap

There are `n` writes and one final empty prefix, so allow `n + 1`
local charges. The calls reuse the same stack level and leave
the arena cursor unchanged. Reuse the source equation and the induction
hypothesis at the same intermediate heap. The equality of the array and
buffer lengths supplies the range of the returned index together with
the bound on the buffer length.
-/

/-- Measure the body at depth `n` with the initial cursor unchanged. -/
theorem fillMeasured (seen : xs.Contents h a) (inside : n ≤ a.size)
    (fits : xs.length < 2 ^ w) (small : v < 2 ^ w) :
    ArenaReturns Paint.program w limit n fillBody ⟨fill_args xs n v, h⟩
      cursor cursor ((n + 1) * toll) := by
  induction n generalizing h a with
  | zero =>
    arena_measure
    case budget => ram_bound [toll]
  | succ i ih =>
    have index : i < a.size := inside
    have size := seen.size_eq
    obtain ⟨mid, written, updated⟩ := seen.write_exists index v
    have shorter : i ≤ (a.set i v index).size := by simp; omega
    obtain ⟨finish, run, _, _⟩ := fill_eval updated shorter v
    have child := ih updated shorter
    fail_if_success arena_measure +calls [(putMeasured written, put_eval written)]
    arena_measure +calls [(putMeasured written, put_eval written), (child, run)]
    case budget => ram_bound [toll, Nat.succ_mul]

end ComplexityDocs.Verification.BodyToll

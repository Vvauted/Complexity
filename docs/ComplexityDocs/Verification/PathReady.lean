/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Computability.Ram.Compiler.Language.Arena.PathTactic

/-!
# Word safety along a successful path

[Observed arrays](ComplexityDocs/Verification/ReadRange.html) ·
[Readiness steps](ComplexityDocs/Verification/ReadyStep.html)

Import `Complexity.Computability.Ram.Compiler.Language.Arena.PathTactic`.
Use `arena_path` on `ArenaReady run w limit depth cursor cursor` for a
particular execution or on `PathReady program w limit depth stmt entry cursor`
to handle all successful executions from one entry. Inspect any remaining
goals. The checks below use `done` to require complete discharge.

```lean
have safe : PathReady program w limit depth stmt entry cursor := by
  arena_path
exact safe run ok
```

Here `ok` proves `control.Satisfies (fun _ => True) (fun _ _ => True) finish`.
For an opaque statement, supply a proof of its contract or expose the
statement before running the tactic.

Start with an independent source execution. Keep its final locals, heap
and control in the goal. The two equal cursors describe a fragment that
leaves the arena position unchanged. A write may still change the heap.
These proofs neither price the execution nor establish its existence.
-/

namespace ComplexityDocs.Verification.PathReady

open Complexity.Language Ram.LanguageCompiler

variable {signatures : List Signature} {program : Program signatures}
  {w limit depth cursor x y i j : Nat} {h next : Heap}
  {xs ys : Buffer .nat} {a : Array Nat} {finish : State [.buffer .nat]}

/-!
## Check the result of each operation

Both factors may fit when the product overflows. Remove only the product
bound to check that the tactic leaves work. The second example proves
the stronger semantic obstruction for an actual overflowing product.
-/

private def scaled (x y : Nat) : Stmt signatures [] .nat :=
  .letPrim (.mul (.nat x) (.nat y)) (.ret (.var .here))

private theorem scaledReady {out : State []} {result : Nat}
    (run : Exec program (scaled x y) ⟨Env.empty, h⟩ out (.returned result))
    (left : x < 2 ^ w) (right : y < 2 ^ w) (product : x * y < 2 ^ w) :
    ArenaReady run w limit depth cursor cursor := by
  fail_if_success (clear product; arena_path; done)
  arena_path

private theorem overflowBlocks {out : State []} {result : Nat}
    (run : Exec program (scaled x y) ⟨Env.empty, h⟩ out (.returned result))
    (overflow : 2 ^ w ≤ x * y) :
    ¬ ArenaReady run w limit depth cursor cursor := by
  intro ready
  cases ready with
  | letPrim fits _ => exact Nat.not_lt_of_ge overflow fits.2.2

/-!
The true arm has room for the increment because `x < y` and `y` fits.
At the maximum word the false arm can still return `x` unchanged.
There is no global assumption that `x + 1` fits, even at width zero.
-/

private def advance (x y : Nat) : Stmt signatures [] .nat :=
  .letPrim (.lt (.nat x) (.nat y))
    (.ite (.var .here)
      (.letPrim (.add (.nat x) (.nat 1)) (.ret (.var .here)))
      (.ret (.nat x)))

private theorem advanceReady {out : State []} {result : Nat}
    (run : Exec program (advance x y) ⟨Env.empty, h⟩ out (.returned result))
    (left : x < 2 ^ w) (right : y < 2 ^ w) :
    ArenaReady run w limit depth cursor cursor := by
  arena_path

/-!
## Simplify nested bindings

Try `arena_path +reduceBindings` when later operations reuse earlier
bindings. It simplifies the right-hand side of a primitive binding before
carrying its value forward, keeping the program and heap intact. The option
can cost more to set up than it saves on short paths.

Here the sum fits, but doubling it can overflow. Delay the final bound
until we have checked the remaining goals for the addition and return.
-/

private def twiceSum (x y : Nat) : Stmt signatures [] .nat :=
  .letPrim (.add (.nat x) (.nat y))
    (.letPrim (.add (.var .here) (.var .here)) (.ret (.var .here)))

private theorem twiceSumReady {out : State []} {result : Nat}
    (run : Exec program (twiceSum x y) ⟨Env.empty, h⟩ out (.returned result))
    (sumFits : x + y < 2 ^ w) (room : Unit → x + y + (x + y) < 2 ^ w) :
    ArenaReady run w limit depth cursor cursor := by
  fail_if_success (clear room; arena_path +reduceBindings; done)
  arena_path +reduceBindings
  · guard_target = x + y + (x + y) < 2 ^ w
    exact room ()
  · guard_target = x + y + (x + y) < 2 ^ w
    exact room ()

/-!
## Bind the observation to the heap of the read

An arbitrary control can be a fault. With success established, the read
supplies its index bound. The descriptor length then bounds the index
as a word. Use the observation and the element bound for the payload.
-/

private def fetch (i : Nat) : Stmt signatures [.buffer .nat] .nat :=
  .read (kind := .nat) (.var .here) (.nat i) (.ret (.var .here))

private theorem fetchReady {control : Control .nat}
    (run : Exec program (fetch i) ⟨Env.cons xs Env.empty, h⟩ finish control)
    (ok : control.Satisfies (fun _ => True) (fun _ _ => True) finish)
    (size : xs.length < 2 ^ w) (obs : xs.Contents h a)
    (small : ∀ k (hk : k < a.size), a[k] < 2 ^ w) :
    ArenaReady run w limit depth cursor cursor := by
  fail_if_success (clear ok; arena_path; done)
  fail_if_success (clear small; arena_path; done)
  arena_path

/-!
Here the store precedes the fragment. Transport the observation through
the actual write using separation. The views may share an object.
-/

private theorem afterWriteReady {result : Nat}
    (run : Exec program (fetch i) ⟨Env.cons ys Env.empty, next⟩ finish (.returned result))
    (size : ys.length < 2 ^ w) (obs : ys.Contents h a)
    (small : ∀ k (hk : k < a.size), a[k] < 2 ^ w)
    (written : h.write xs j x = .ok next) (apart : xs.Disjoint ys) :
    ArenaReady run w limit depth cursor cursor := by
  fail_if_success (clear apart; arena_path; done)
  have fresh : ys.Contents next a := obs.write_of_disjoint written apart
  arena_path

/-!
## Package the same read before choosing an outcome

The conditional form needs neither a return value nor a final state.
Apply it to the actual execution and success proof when both are available.
-/

private theorem fetchPath (size : xs.length < 2 ^ w) (obs : xs.Contents h a)
    (small : ∀ k (hk : k < a.size), a[k] < 2 ^ w) :
    Ram.LanguageCompiler.PathReady program w limit depth (fetch i)
      ⟨Env.cons xs Env.empty, h⟩ cursor := by
  fail_if_success (clear small; arena_path; done)
  arena_path

private theorem applyFetchPath {control : Control .nat}
    (run : Exec program (fetch i) ⟨Env.cons xs Env.empty, h⟩ finish control)
    (ok : control.Satisfies (fun _ => True) (fun _ _ => True) finish)
    (size : xs.length < 2 ^ w) (obs : xs.Contents h a)
    (small : ∀ k (hk : k < a.size), a[k] < 2 ^ w) :
    ArenaReady run w limit depth cursor cursor :=
  fetchPath size obs small run ok

/-!
## Why a conditional proof needs a separate successful execution

Reading exactly at the end cannot succeed. Any conditional safety proof
for that entry is vacuous. In particular it cannot establish totality.
-/

private theorem noSuccess : ¬ ∃ final control,
    Exec program (fetch xs.length) ⟨Env.cons xs Env.empty, h⟩ final control ∧
      control.Satisfies (fun _ => True) (fun _ _ => True) final := by
  rintro ⟨_, _, run, ok⟩
  exact Nat.lt_irrefl xs.length (Exec.read_index_lt_length run ok)

private theorem vacuous : (∀ final control
    (run : Exec program (fetch xs.length) ⟨Env.cons xs Env.empty, h⟩ final control),
    control.Satisfies (fun _ => True) (fun _ _ => True) final →
      ArenaReady run w limit depth cursor cursor) ∧
    ¬ ∃ final control,
      Exec program (fetch xs.length) ⟨Env.cons xs Env.empty, h⟩ final control ∧
        control.Satisfies (fun _ => True) (fun _ _ => True) final :=
  ⟨fun final control run ok => (noSuccess ⟨final, control, run, ok⟩).elim, noSuccess⟩

/-!
## Two more semantic boundaries

Writing a large value through the very same view invalidates any
description in which all elements still fit. Separately, allocating
one cell and falling through advances the cursor, even if the binding
is immediately dropped.
-/

private theorem stale (written : h.write xs i x = .ok next) (large : 2 ^ w ≤ x)
    (small : ∀ k (hk : k < a.size), a[k] < 2 ^ w) : ¬ xs.Contents next a := by
  intro observed
  obtain ⟨hi, rfl⟩ := observed.getElem_of_read (Heap.read_write written)
  exact Nat.not_lt_of_ge large (small i hi)

private theorem allocAdvances {out : State []}
    (run : Exec program
      (.alloc (kind := .nat) (.nat 1) (.nat 0) .skip : Stmt _ [] .unit)
      ⟨Env.empty, h⟩ out .normal) :
    ¬ ArenaReady run w limit depth cursor cursor := by
  fail_if_success have : ArenaReady run w limit depth cursor cursor := by arena_path; done
  intro ready
  cases ready with
  | alloc _ _ body =>
    cases body

end ComplexityDocs.Verification.PathReady

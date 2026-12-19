import Complexity.Language.Syntax
import Complexity.Computability.Ram.Compiler.Language.Arena.PathTactic

/-!
# Bounding a read after several writes

Use `arena_path` for word safety along a successful source path. In `revise`,
either write could hit the cell read through `q`. The value at the end is
bounded if the original cell and both possible replacements fit. The
indices and views may overlap. A successful path supplies the access
equations, including the actual intermediate heap.

For a standalone inequality, use `read_bound` with a successful natural
read in context. Neither tactic proves that the program succeeds or
bounds its running time.
-/

namespace Complexity.Language.ReadPredicate

open Ram.LanguageCompiler

source_program Probe where
  def inspectCell (q : Buffer Nat) (k : Nat) : Nat := do
    let x ← q.get k
    return x

  def revise (p : Buffer Nat) (q : Buffer Nat) (r : Buffer Nat)
      (i : Nat) (j : Nat) (k : Nat) (a : Nat) (b : Nat) : Nat := do
    p.set i a
    r.set j b
    let x ← q.get k
    return x

  def checkOld (q : Buffer Nat) (k : Nat) (old : Nat) (bad : Nat) : Nat := do
    let x ← q.get k
    if x == old then
      return x
    else
      return bad

section
variable {p q r : Buffer .nat} {flags : Buffer .bool} {i j k a b w cap d c old bad : Nat}
    {h m t u : Heap} {arr : Array Nat}

/-!
## Supplying the evidence

A callback at the current heap suffices directly. With an entry callback
instead, connect the two writes at `m`. A Boolean write cannot replace a
natural cell, so in the mixed case only the first payload needs a natural
bound. Here the original range comes from an observed array.
-/

private theorem guard_current
    (_pos : 0 < w)
    (len : q.length < 2 ^ w)
    (now : ∀ {n x : Nat}, t.read q n = .ok x → x < 2 ^ w) :
    PathReady Probe.program w cap d Probe.inspectCellBody ⟨Probe.inspectCell_args q k, t⟩ c := by
  arena_path

private theorem guard_twoEdges
    (_pos : 0 < w)
    (len : q.length < 2 ^ w)
    (ha : a < 2 ^ w)
    (hb : b < 2 ^ w)
    (start : ∀ {n x : Nat}, h.read q n = .ok x → x < 2 ^ w)
    (firstStore : h.write p i a = .ok m)
    (secondStore : m.write r j b = .ok t) :
    PathReady Probe.program w cap d Probe.inspectCellBody ⟨Probe.inspectCell_args q k, t⟩ c := by
  arena_path

private theorem guard_mixed
    (_pos : 0 < w)
    (len : q.length < 2 ^ w)
    (ha : a < 2 ^ w)
    (obs : q.Contents h arr)
    (small : ∀ n (hn : n < arr.size), arr[n] < 2 ^ w)
    (firstStore : h.write p i a = .ok m)
    (flagStore : m.write flags j true = .ok t) :
    PathReady Probe.program w cap d Probe.inspectCellBody ⟨Probe.inspectCell_args q k, t⟩ c := by
  arena_path

/-!
When the writes belong to the action itself, supply the view lengths and
the two payload bounds. The proof needs no separate equations for the
stores and no repeated range proof for the returned cell.
-/

private theorem guard_inProgram
    (_pos : 0 < w)
    (len : q.length < 2 ^ w)
    (lp : p.length < 2 ^ w)
    (lr : r.length < 2 ^ w)
    (ha : a < 2 ^ w)
    (hb : b < 2 ^ w)
    (start : ∀ {n x : Nat}, h.read q n = .ok x → x < 2 ^ w) :
    PathReady Probe.program w cap d Probe.reviseBody ⟨Probe.revise_args p q r i j k a b, h⟩ c := by
  arena_path

/-!
## Where the proof must stop

Each check clears the assumed certificate before trying `arena_path`.
The identity proof lets Lean check that the tactic failed to close the
goal without granting readiness to any caller.

The first three checks omit a store bound, disconnect the heaps, or give
a bound at a wider word size. The last three illustrate a possible miss,
a possible change of value, and a possible hit by the first write even
when the second replacement fits. In `checkOld`, a changed word can
select the branch returning the unconstrained `bad`.
-/

private theorem guard_unbounded
    (_pos : 0 < w)
    (_len : q.length < 2 ^ w)
    (_lp : p.length < 2 ^ w)
    (_lr : r.length < 2 ^ w)
    (_ha : a < 2 ^ w)
    (_start : ∀ {n x : Nat}, h.read q n = .ok x → x < 2 ^ w) :
    let P := PathReady Probe.program w cap d Probe.reviseBody
      ⟨Probe.revise_args p q r i j k a b, h⟩ c
    P → P := by
  dsimp only
  intro cert
  fail_if_success (clear cert; solve | arena_path)
  exact cert

private theorem guard_broken
    (_pos : 0 < w)
    (_len : q.length < 2 ^ w)
    (_ha : a < 2 ^ w)
    (_hb : b < 2 ^ w)
    (_start : ∀ {n x : Nat}, h.read q n = .ok x → x < 2 ^ w)
    (_firstStore : h.write p i a = .ok m)
    (_gap : u.write r j b = .ok t) :
    let P := PathReady Probe.program w cap d Probe.inspectCellBody ⟨Probe.inspectCell_args q k, t⟩ c
    P → P := by
  dsimp only
  intro cert
  fail_if_success (clear cert; solve | arena_path)
  exact cert

private theorem guard_stale
    (_pos : 0 < w)
    (_len : q.length < 2 ^ w)
    (_obs : q.Contents h arr)
    (_small : ∀ n (hn : n < arr.size), arr[n] < 2 ^ w)
    (_firstStore : h.write p i a = .ok m)
    (_flagStore : m.write flags j true = .ok t)
    (_loose : a < 2 ^ (w + 1)) :
    let P := PathReady Probe.program w cap d Probe.inspectCellBody ⟨Probe.inspectCell_args q k, t⟩ c
    P → P := by
  dsimp only
  intro cert
  fail_if_success (clear cert; solve | arena_path)
  exact cert

private theorem guard_unknown
    (_pos : 0 < w)
    (_len : q.length < 2 ^ w)
    (_ha : a < 2 ^ w)
    (_hb : b < 2 ^ w)
    (_firstStore : h.write p i a = .ok m)
    (_secondStore : m.write r j b = .ok t) :
    let P := PathReady Probe.program w cap d Probe.inspectCellBody ⟨Probe.inspectCell_args q k, t⟩ c
    P → P := by
  dsimp only
  intro cert
  fail_if_success (clear cert; solve | arena_path)
  exact cert

private theorem guard_exact
    (_pos : 0 < w)
    (_len : q.length < 2 ^ w)
    (_ha : a < 2 ^ w)
    (_hb : b < 2 ^ w)
    (_start : ∀ {n x : Nat}, h.read q n = .ok x → x < 2 ^ w)
    (_firstStore : h.write p i a = .ok m)
    (_secondStore : m.write r j b = .ok t)
    (_before : h.read q k = .ok old)
    (_hold : old < 2 ^ w) :
    let P := PathReady Probe.program w cap d Probe.checkOldBody
      ⟨Probe.checkOld_args q k old bad, t⟩ c
    P → P := by
  dsimp only
  intro cert
  fail_if_success (clear cert; solve | arena_path)
  exact cert

private theorem guard_missingFirst
    (_pos : 0 < w)
    (_len : q.length < 2 ^ w)
    (_hb : b < 2 ^ w)
    (_start : ∀ {n x : Nat}, h.read q n = .ok x → x < 2 ^ w)
    (_firstStore : h.write p i a = .ok m)
    (_secondStore : m.write r j b = .ok t) :
    let P := PathReady Probe.program w cap d Probe.inspectCellBody ⟨Probe.inspectCell_args q k, t⟩ c
    P → P := by
  dsimp only
  intro cert
  fail_if_success (clear cert; solve | arena_path)
  exact cert

/-!
## Asking for two different bounds

The original read contracts give the bounds in one order, and the
replacement bounds arrive in reverse order. Neither bound is assumed
stronger. Each goal selects the evidence it needs for the same read.
-/

private theorem bothBounds {B C v : Nat}
    (belowB : ∀ {n x : Nat}, h.read q n = .ok x → x < B)
    (belowC : ∀ {n x : Nat}, h.read q n = .ok x → x < C)
    (fitsC : a < C) (fitsB : a < B)
    (written : h.write p i a = .ok t) (loaded : t.read q k = .ok v) :
    v < B ∧ v < C := by
  constructor <;> read_bound

end
end Complexity.Language.ReadPredicate

/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Examples.Language.SegmentBeats.Bridge
import Examples.Language.SegmentBeats.Execution
import Examples.Language.SegmentBeats.Amortized

/-! # Consecutive range caps on a preloaded arena

Each next entry is the projection of the previous halted RAM state.
The caller supplies the initial memory, capacity and fitting requests.
Loading the tree and scheduling requests lie outside the function invocations.
-/

namespace Complexity.Examples.SegmentBeats
open Complexity.Language Complexity.Language.Examples.SegmentBeats Ram.LanguageCompiler

variable {w h limit cursor K B : Nat} {t : Views} {x : Nat → Nat}
  {e : Heap} {entry : Ram.Source.State w} {place : Nat → Ram.Word w} {us : List Cut}

/-- Root call for a perfect tree. -/
abbrev rootArgs (t : Views) (h : Nat) (u : Cut) :=
  Beats.chmin_args t.mx t.snd t.cnt t.sm 1 0 (0 + 2^h) u.lo u.hi u.cap

private theorem validRead {b : Buffer .nat} {v : Nat} (r : e.read b 1 = .ok v) :
    b.Valid e := by
  obtain ⟨vs, found, extent, _⟩ := Heap.read_eq_ok_iff.mp r
  exact ⟨vs, found, extent⟩

theorem Rep.rooted (r : Rep t K e 1 x 0 h) (u : Cut) : (rootArgs t h u).Rooted e := by
  intro τ v
  cases v with
  | here => exact (validRead r.row.mx).rooted
  | there v =>
    cases v with
    | here => exact (validRead r.row.snd).rooted
    | there v =>
      cases v with
      | here => exact (validRead r.row.cnt).rooted
      | there v =>
        cases v with
        | here => exact (validRead r.row.sm).rooted
        | there v =>
          repeat' (cases v <;> first | exact True.intro | rename_i v)

/-- Expected whole-tree sum after each update, in order. -/
def sums (x : Nat → Nat) (h : Nat) : List Cut → List Nat
  | [] => []
  | u :: us => (stats (u.apply x) 0 h).total :: sums (u.apply x) h us

/-- A chain of actual executions. Indices include initial and final
placement, heap and RAM data, all replies and the sum of actual step counts. -/
inductive Calls (t : Views) (h limit cursor : Nat) {w : Nat} :
    (Nat → Ram.Word w) → Heap → Ram.Source.State w → List Cut →
    (Nat → Ram.Word w) → Heap → Ram.Source.State w → List Nat → Nat → Prop where
  | nil {p e s} : Calls t h limit cursor p e s [] p e s [] 0
  | cons {p e s u us q f z replies steps}
      (launch : FunctionArenaLaunch Beats.program Beats.chminId (h+1) limit p
        (rootArgs t h u) e cursor s)
      (out : FunctionArenaExecution Beats.program Beats.chminId (h+1) limit p
        (rootArgs t h u) e s)
      (same : out.cursor = cursor)
      (space : ∀ address ∈ out.heapAccesses, address.toNat < storage limit h)
      (tail : Calls t h limit cursor out.finalPlacement out.heap out.nextEntry us
        q f z replies steps) :
      Calls t h limit cursor p e s (u :: us) q f z (out.value :: replies)
        (out.result.steps + steps)

/-- No time premise. Only the initial representation and arena are supplied. -/
theorem Rep.calls (r : Rep t K e 1 x 0 h) (sep : Separate t)
    (idx : 2 * 2^h ≤ B) (fit : K * 2^h < B) (width : B ≤ 2^w)
    (capacity : FunctionCapacity Beats.program Beats.chminId w (h+1) limit)
    (arena : ArenaRep place cursor limit e entry)
    (pos : ∀ u ∈ us, 0 < u.cap) (args : ∀ u ∈ us, EnvFits w (rootArgs t h u)) :
    ∃ q f z steps, Calls t h limit cursor place e entry us q f z (sums x h us) steps ∧
      Rep t K f 1 ((us.map Action.chmin).foldl Action.next x) 0 h ∧
      ArenaRep q cursor limit f z ∧
      steps ≤ toll * work x 0 h (us.map Action.chmin) + us.length * price 0 := by
  induction us generalizing place e entry x with
  | nil => exact ⟨place, e, entry, 0, .nil, r, arena, Nat.zero_le _⟩
  | cons u us ih =>
    obtain ⟨f, d, trace, depth, next, _⟩ := r.visit sep (by decide) idx fit (pos u (by simp))
    have launch : FunctionArenaLaunch Beats.program Beats.chminId (h+1) limit place
        (rootArgs t h u) e cursor entry :=
      ⟨capacity, args u (by simp), r.rooted u, arena⟩
    obtain ⟨out, ⟨value, heap⟩, same, paid, space⟩ := trace.executeAt depth width launch
    have mem : ArenaRep out.finalPlacement cursor limit out.heap out.nextEntry := by
      rw [← same]
      exact out.memory
    rw [← heap] at next
    obtain ⟨q, g, z, steps, calls, final, memory, bound⟩ := ih next mem
      (fun v hv => pos v (List.mem_cons_of_mem _ hv))
      (fun v hv => args v (List.mem_cons_of_mem _ hv))
    refine ⟨q, g, z, out.result.steps + steps, ?_, final, memory, ?_⟩
    · rw [sums, ← value]
      exact .cons launch out same space calls
    · rw [price_affine] at paid
      simp only [List.map_cons, work, Action.visits, Action.next, List.length_cons,
        Nat.mul_add, Nat.succ_mul]
      omega

/-- The initial potential and the logarithmic envelope bound the same
chain of halted calls, each charged its fixed trampoline overhead. -/
theorem Rep.sequence (r : Rep t K e 1 x 0 h) (sep : Separate t)
    (idx : 2 * 2^h ≤ B) (fit : K * 2^h < B) (width : B ≤ 2^w)
    (capacity : FunctionCapacity Beats.program Beats.chminId w (h+1) limit)
    (arena : ArenaRep place cursor limit e entry)
    (pos : ∀ u ∈ us, 0 < u.cap) (args : ∀ u ∈ us, EnvFits w (rootArgs t h u)) :
    ∃ q f z steps, Calls t h limit cursor place e entry us q f z (sums x h us) steps ∧
      Rep t K f 1 ((us.map Action.chmin).foldl Action.next x) 0 h ∧
      ArenaRep q cursor limit f z ∧
      steps + toll * (2 * potential ((us.map Action.chmin).foldl Action.next x) 0 h) ≤
        toll * (us.length * (1 + 8*h) + 2 * potential x 0 h) + us.length * price 0 ∧
      steps ≤ toll * (8 * (2^h + us.length) * (1 + Nat.log 2 (2^h))) +
        us.length * price 0 := by
  obtain ⟨q, f, z, steps, calls, rep, final, bound⟩ := r.calls sep idx fit width capacity arena pos args
  have ok : ∀ a ∈ us.map Action.chmin, a.Valid := by
    intro a ha
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ha
    exact pos u hu
  have pay := Nat.mul_le_mul_left toll (telescope x 0 h _ ok)
  have log := Nat.mul_le_mul_left toll (visits_log x 0 h (2^h) rfl _ ok)
  rw [List.length_map, Nat.mul_add toll (work _ _ _ _)] at pay
  rw [List.length_map] at log
  exact ⟨q, f, z, steps, calls, rep, final, by omega, by omega⟩

/-- A nonempty batch cannot be launched with insufficient stack capacity. -/
example {u : Cut} {q f z replies steps}
    (small : 2^w ≤ storage limit h) :
    ¬Calls t h limit cursor place e entry (u :: us) q f z replies steps := by
  intro runs
  cases runs with
  | cons launch _ _ _ _ => exact Nat.not_lt_of_le small launch.stackCapacity

end Complexity.Examples.SegmentBeats

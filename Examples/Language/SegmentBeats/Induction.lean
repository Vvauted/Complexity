/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Language.Syntax.Induction
import Examples.Language.SegmentBeats.Machine.Source
import Examples.Language.SegmentBeats.Representation.Storage

/-!
# Footprint of a successful recursive range update

The source equation alone suffices for the absolute-cell frame, including
when columns overlap. Separation is used only to recover other logical rows.
This argument imposes no bound on recursion and proves no termination claim.
-/

namespace Complexity.Examples.SegmentBeats
open Complexity.Language Complexity.Language.Examples.SegmentBeats

/-- Other subtrees can be used again even on the same four views. -/
def OutsideTree (t : Views) (e f : Heap) (p : Nat) :=
  ∀ ⦃q a⦄, ¬Below p q → Row t e q a → Row t f q a

/-- Absolute cells of the four columns at valid indices in the subtree.
An index beyond a slice cannot grant access to the adjacent column. -/
def subtreeCells (t : Views) (p : Nat) : Set (Nat × Nat) :=
  {cell | ∃ v : Buffer .nat, (v = t.mx ∨ v = t.snd ∨ v = t.cnt ∨ v = t.sm) ∧
    ∃ i, Below p i ∧ i < v.length ∧ cell = (v.object, v.offset + i)}

variable {t : Views} {e f : Heap} {mx snd cnt sm : Buffer .nat}
  {p q lo hi ql qr cap s : Nat}

theorem subtreeCells_subset (sub : Below p q) : subtreeCells t q ⊆ subtreeCells t p := by
  rintro _ ⟨v, col, i, d, bound, rfl⟩
  exact ⟨v, col, i, sub.trans d, bound, rfl⟩

private theorem store_frame {v : Buffer .nat} {x : Nat}
    (w : e.write v p x = .ok f) (col : v = t.mx ∨ v = t.snd ∨ v = t.cnt ∨ v = t.sm) :
    Heap.PreservesOutside (subtreeCells t p) e f := by
  obtain ⟨_, _, _, bound, _⟩ := Heap.write_eq_ok_iff.mp w
  exact .write w ⟨v, col, p, .root, bound, rfl⟩

private theorem lower_frame (snd : Buffer .nat)
    (success : Beats.lower mx cnt sm p cap e = Part.some (.ok s, f)) :
    Heap.PreservesOutside (subtreeCells ⟨mx, snd, cnt, sm⟩ p) e f := by
  induction success using Beats.lower.induct_eval
  rename_i first _ last _
  exact .trans (store_frame first (.inl rfl)) (store_frame last (.inr (.inr (.inr rfl))))

private theorem pull_stores {a b c : Heap} {x y z w : Nat}
    (total : e.write sm p x = .ok a) (top : a.write mx p y = .ok b)
    (second : b.write snd p z = .ok c) (count : c.write cnt p w = .ok f) :
    Heap.PreservesOutside (subtreeCells ⟨mx, snd, cnt, sm⟩ p) e f :=
  .trans (store_frame total (.inr (.inr (.inr rfl)))) <|
    .trans (store_frame top (.inl rfl)) <|
      .trans (store_frame second (.inr (.inl rfl))) (store_frame count (.inr (.inr (.inl rfl))))

private theorem pull_frame {l r ls rs : Nat}
    (success : Beats.pull mx snd cnt sm p l r ls rs e = Part.some (.ok s, f)) :
    Heap.PreservesOutside (subtreeCells ⟨mx, snd, cnt, sm⟩ p) e f := by
  induction success using Beats.pull.induct_eval
  all_goals apply pull_stores <;> assumption

private theorem route_heap {x a : Nat}
    (called : CallEvidence Beats.program Beats.routeId
      (Beats.route_args lo hi ql qr cap x a) e s f) : e = f :=
  (called.post (route_total lo hi ql qr cap x a e) ⟨rfl, rfl⟩).2.symm

/-- Both push operations, both recursive calls and the join compose on
their actual successive heaps. No representation or separation is required. -/
theorem chmin_frame
    (success : Beats.chmin t.mx t.snd t.cnt t.sm p lo hi ql qr cap e = Part.some (.ok s, f)) :
    Heap.PreservesOutside (subtreeCells t p) e f := by
  obtain ⟨mx, snd, cnt, sm⟩ := t
  dsimp only at success
  induction success using Beats.chmin.induct_cert with
  | case1 =>
    rename_i route _ _ _ _
    rw [route_heap route]
    exact .refl _ _
  | case2 =>
    rename_i route _ _ _ _ cut _
    rw [route_heap route]
    exact lower_frame _ cut.success
  | case3 mx snd cnt sm p =>
    rename_i route _ _ _ _ pushL _ _ pushR _ _ _ left _ _ _ right _ _ join _
    have dl : Below p (p+p) := by
      by_cases h : p = 0
      · subst p; exact .root
      exact .step .root (by omega) (by omega)
    have dr : Below p (p+p+1) := .step .root (by omega) (by omega)
    rw [route_heap route]
    exact .trans ((lower_frame snd pushL.success).mono (subtreeCells_subset dl)) <|
      .trans ((lower_frame snd pushR.success).mono (subtreeCells_subset dr)) <|
        .trans (left.mono (subtreeCells_subset dl)) <|
          .trans (right.mono (subtreeCells_subset dr)) (pull_frame join.success)

/-- Recover all four reads at an unrelated index. Disjoint slices of a
single object suffice, even when their absolute offsets are adjacent. -/
theorem outsideTree_of_frame (sep : Separate t)
    (frame : Heap.PreservesOutside (subtreeCells t p) e f) : OutsideTree t e f p := by
  intro q a away old
  have keep {v : Buffer .nat} {x : Nat} (read : e.read v q = .ok x)
      (ma : v = t.mx ∨ v.Disjoint t.mx) (sa : v = t.snd ∨ v.Disjoint t.snd)
      (ca : v = t.cnt ∨ v.Disjoint t.cnt) (ta : v = t.sm ∨ v.Disjoint t.sm) :
      f.read v q = .ok x := by
    refine (frame.read_eq v q ?_).trans read
    rintro ⟨w, col, i, d, bound, eq⟩
    have rel : v = w ∨ v.Disjoint w := by
      rcases col with rfl | rfl | rfl | rfl
      · exact ma
      · exact sa
      · exact ca
      · exact ta
    rcases rel with rfl | disj
    · have same : q = i := Nat.add_left_cancel (congrArg Prod.snd eq)
      exact away (same.symm ▸ d)
    · obtain ⟨_, _, _, valid, _⟩ := Heap.read_eq_ok_iff.mp read
      exact disj.location_ne valid bound eq
  exact ⟨keep old.mx (.inl rfl) (.inr sep.ma) (.inr sep.mu) (.inr sep.ms),
    keep old.snd (.inr sep.ma.symm) (.inl rfl) (.inr sep.au) (.inr sep.as'),
    keep old.cnt (.inr sep.mu.symm) (.inr sep.au.symm) (.inl rfl) (.inr sep.us),
    keep old.sm (.inr sep.ms.symm) (.inr sep.as'.symm) (.inr sep.us.symm) (.inl rfl)⟩

theorem chmin_outside (sep : Separate t)
    (success : Beats.chmin t.mx t.snd t.cnt t.sm p lo hi ql qr cap e = Part.some (.ok s, f)) :
    OutsideTree t e f p :=
  outsideTree_of_frame sep (chmin_frame success)

section Checks

-- A packed row of four adjacent slices. The first valid index of the
-- second column coincides with an invalid descendant index of the first.
private def packed : Views := ⟨⟨0, 0, 4⟩, ⟨0, 4, 4⟩, ⟨0, 8, 4⟩, ⟨0, 12, 4⟩⟩

private theorem packed_sep : Separate packed := by
  constructor <;> right <;> apply Set.disjoint_left.mpr <;>
    simp only [packed, Set.mem_Ico] <;> omega

example (success : Beats.chmin packed.mx packed.snd packed.cnt packed.sm
    1 lo hi ql qr cap e = Part.some (.ok s, f)) :
    OutsideTree packed e f 1 ∧ f.read packed.snd 0 = e.read packed.snd 0 := by
  refine ⟨chmin_outside packed_sep success, (chmin_frame (t := packed) success).read_eq _ _ ?_⟩
  rintro ⟨v, col, i, d, bound, eq⟩
  have := d.le
  rcases col with rfl | rfl | rfl | rfl <;> simp [packed] at bound eq <;> omega

-- Check a split on an actual two-leaf tree. Both recursive calls mutate
-- the shared array. The leaf maxima and sums are the parameters x and y.
private def treeHeap (x y : Nat) : Heap :=
  ⟨#[.buffer .nat #[0, 5, x, y, 0, 4, 0, 0, 0, 1, 1, 1, 0, 9, x, y]]⟩

private def joined : Heap :=
  ⟨#[.buffer .nat #[0, 3, 3, 3, 0, 0, 0, 0, 0, 2, 1, 1, 0, 6, 3, 3]]⟩

private theorem packed_split :
    Beats.chmin packed.mx packed.snd packed.cnt packed.sm 1 0 2 0 2 3 (treeHeap 5 4) =
      Part.some (.ok 6, joined) := by
  have pushL : Beats.lower packed.mx packed.cnt packed.sm 2 5 (treeHeap 5 4) =
      Part.some (.ok 5, treeHeap 5 4) := by
    rw [Beats.lower_eq]
    apply Part.eq_some_iff.mpr
    simp +ground [source_eval]
  have pushR : Beats.lower packed.mx packed.cnt packed.sm 3 5 (treeHeap 5 4) =
      Part.some (.ok 4, treeHeap 5 4) := by
    rw [Beats.lower_eq]
    apply Part.eq_some_iff.mpr
    simp +ground [source_eval]
  have left : Beats.chmin packed.mx packed.snd packed.cnt packed.sm 2 0 1 0 2 3 (treeHeap 5 4) =
      Part.some (.ok 3, treeHeap 3 4) := by
    rw [Beats.chmin_eq]
    simp [source_eval, route_eval, action, Beats.lower_eq,
      show (treeHeap 5 4).read packed.mx 2 = .ok 5 from rfl,
      show (treeHeap 5 4).read packed.snd 2 = .ok 0 from rfl]
    apply Part.eq_some_iff.mpr
    simp +ground [source_eval]
  have right : Beats.chmin packed.mx packed.snd packed.cnt packed.sm 3 1 2 0 2 3 (treeHeap 3 4) =
      Part.some (.ok 3, treeHeap 3 3) := by
    rw [Beats.chmin_eq]
    simp [source_eval, route_eval, action, Beats.lower_eq,
      show (treeHeap 3 4).read packed.mx 3 = .ok 4 from rfl,
      show (treeHeap 3 4).read packed.snd 3 = .ok 0 from rfl]
    apply Part.eq_some_iff.mpr
    simp +ground [source_eval]
  have join : Beats.pull packed.mx packed.snd packed.cnt packed.sm 1 2 3 3 3 (treeHeap 3 3) =
      Part.some (.ok 6, joined) := by
    rw [Beats.pull_eq]
    apply Part.eq_some_iff.mpr
    simp +ground [source_eval]
  have top : (treeHeap 5 4).read packed.mx 1 = .ok 5 := rfl
  have snd : (treeHeap 5 4).read packed.snd 1 = .ok 4 := rfl
  rw [Beats.chmin_eq]
  simp [source_eval, top, snd, route_eval, action, pushL, pushR, left, right, join]

example : OutsideTree packed (treeHeap 5 4) joined 1 :=
  chmin_outside packed_sep packed_split

-- A right call starting on the stale heap cannot produce the observed
-- post-state. It would have to change the left maximum from five to three.
private theorem stale_right :
    ¬ CallEvidence Beats.program Beats.chminId
      (Beats.chmin_args packed.mx packed.snd packed.cnt packed.sm 3 1 2 0 2 3)
      (treeHeap 5 4) (3 : Nat) (treeHeap 3 3) := by
  intro stale
  have old : Row packed (treeHeap 5 4) 2 ⟨5, 5, 0, 1⟩ := ⟨rfl, rfl, rfl, rfl⟩
  have away : ¬ Below 3 2 := fun d => (by decide : ¬ 3 ≤ 2) d.le
  have after := chmin_outside packed_sep stale.success away old
  have impossible : (3 : Nat) = 5 := Except.ok.inj after.mx
  contradiction

-- Now mx[1] and snd[0] coincide. The successful cut changes an outside
-- row even though the absolute-cell frame still holds.
private def shifted : Views := ⟨⟨0, 0, 2⟩, ⟨0, 1, 2⟩, ⟨0, 3, 2⟩, ⟨0, 5, 2⟩⟩
private def shared (x y : Nat) : Heap := ⟨#[.buffer .nat #[0, x, 0, 0, 1, 0, y]]⟩

private theorem shifted_cut :
    Beats.chmin shifted.mx shifted.snd shifted.cnt shifted.sm 1 0 1 0 1 3 (shared 5 5) =
      Part.some (.ok 3, shared 3 3) := by
  have top : (shared 5 5).read shifted.mx 1 = .ok 5 := rfl
  have second : (shared 5 5).read shifted.snd 1 = .ok 0 := rfl
  have count : (shared 5 5).read shifted.cnt 1 = .ok 1 := rfl
  have sum : (shared 5 5).read shifted.sm 1 = .ok 5 := rfl
  have first : (shared 5 5).write shifted.mx 1 3 = .ok (shared 3 5) := rfl
  have last : (shared 3 5).write shifted.sm 1 3 = .ok (shared 3 3) := rfl
  have cut : Beats.lower shifted.mx shifted.cnt shifted.sm 1 3 (shared 5 5) =
      Part.some (.ok 3, shared 3 3) := by
    rw [Beats.lower_eq]
    simp [source_eval, top, count, sum, first, last]
  rw [Beats.chmin_eq]
  simp [source_eval, top, second, route_eval, action, cut]

-- The same arguments on another heap can succeed with a different sum.
-- The exact contract for the cut at five is only valid on its own entry.
private theorem cut_needs_entry : ¬ FunctionTotal Beats.program Beats.chminId
    (fun args _ => args =
      Beats.chmin_args shifted.mx shifted.snd shifted.cnt shifted.sm 1 0 1 0 1 3)
    (fun _ _ value final => value = (3 : Nat) ∧ final = shared 3 3) := by
  intro unrestricted
  have skipped : Beats.chmin shifted.mx shifted.snd shifted.cnt shifted.sm 1 0 1 0 1 3
      (shared 2 2) = Part.some (.ok 2, shared 2 2) := by
    rw [Beats.chmin_eq]
    simp [source_eval, route_eval, action,
      show (shared 2 2).read shifted.mx 1 = .ok 2 from rfl,
      show (shared 2 2).read shifted.snd 1 = .ok 0 from rfl,
      show (shared 2 2).read shifted.sm 1 = .ok 2 from rfl]
  have ce : CallEvidence Beats.program Beats.chminId
      (Beats.chmin_args shifted.mx shifted.snd shifted.cnt shifted.sm 1 0 1 0 1 3)
      (shared 2 2) (2 : Nat) (shared 2 2) := ⟨skipped⟩
  have bad : (2 : Nat) = 3 := (ce.post unrestricted rfl).1
  contradiction

example : Heap.PreservesOutside (subtreeCells shifted 1) (shared 5 5) (shared 3 3) ∧
    ¬ OutsideTree shifted (shared 5 5) (shared 3 3) 1 := by
  refine ⟨chmin_frame shifted_cut, ?_⟩
  intro preserved
  have before : Row shifted (shared 5 5) 0 ⟨0, 0, 5, 0⟩ := ⟨rfl, rfl, rfl, rfl⟩
  have after := preserved (fun h => Nat.not_succ_le_zero 0 h.le) before
  have impossible : (3 : Nat) = 5 := Except.ok.inj after.snd
  contradiction

example (success : Beats.chmin t.mx t.snd t.cnt t.sm p lo hi ql qr cap e =
    Part.some (.ok s, f)) {g : Heap} (different : f ≠ g) :
    Beats.chmin t.mx t.snd t.cnt t.sm p lo hi ql qr cap e ≠ Part.some (.ok s, g) := by
  intro changed
  exact different (congrArg Prod.snd (Part.some_injective (success.symm.trans changed)))

example {err : Fault} (fault : Beats.chmin t.mx t.snd t.cnt t.sm p lo hi ql qr cap e =
    Part.some (.error err, f)) {g : Heap} :
    Beats.chmin t.mx t.snd t.cnt t.sm p lo hi ql qr cap e ≠ Part.some (.ok s, g) := by
  intro success
  cases Part.some_injective (fault.symm.trans success)

end Checks

end Complexity.Examples.SegmentBeats

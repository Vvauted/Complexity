/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Examples.Language.SuffixAutomaton.Representation.Path

/-! # The concrete writes of an extension, including clone payloads -/

namespace Complexity.Language.Examples.SuffixAutomaton.Bridge

variable {a t out : Table} {f last b p q next i r : Nat} {ps : List Nat}

/-- Apply only the selected-column writes of one walk in execution order. -/
def paint (a : Table) (b v : Nat) (xs : List Nat) : Table :=
  xs.foldl (fun t s => put t (4*s+2+b) v) a

/-- Intermediate table at the end of the first walk. -/
def prepared (a : Table) (last f b : Nat) (xs : List Nat) :=
  paint (put a (4*f) (len a last+1)) b f xs

/-- All cases after the missing run. Target and length tests are on
the original table. Clone contents come from the intermediate table. -/
inductive Finish (a t : Table) (f b : Nat) (out : Table) (next r : Nat) :
    List Nat → Prop
  | root : out = put t (4*f+1) 1 → next = f+1 → r = 0 → Finish a t f b out next r []
  | direct {p ps q} : q = arc a p b → 0 < q → q < f → len a p + 1 = len a q →
      out = put t (4*f+1) q → next = f+1 → r = 0 → Finish a t f b out next r (p :: ps)
  | split {p ps q ys zs} : q = arc a p b → 0 < q → q < f → len a p + 1 < len a q →
      p :: ps = ys ++ zs → ys.length = r → (∀ s ∈ ys, arc a s b = q) →
      (∀ s ss, zs = s :: ss → arc a s b ≠ q) →
      out = paint (clone t f p q) b (f+1) ys → next = f+2 →
      Finish a t f b out next r (p :: ps)

private theorem red_cut (path : Path a f p ps) (hb : b < 2) (lo : 0 < q)
    (frame : Reads a t b ps) (run : Walk f b out next t p q 0 r) :
    ∃ ys zs, ps = ys ++ zs ∧ ys.length = r ∧ (∀ s ∈ ys, arc a s b = q) ∧
      (∀ s ss, zs = s :: ss → arc a s b ≠ q) ∧
      out = paint t b (f+1) ys ∧ next = f+2 := by
  induction path generalizing t r with
  | nil =>
    cases run with
    | done _ _ _ _ eq hn => exact ⟨[], [], rfl, rfl, by simp, by simp, eq, hn⟩
    | root => omega
    | direct | split | redirect => omega
  | @cons p ps pos old lt tail ih =>
    obtain ⟨l,d⟩ := frame p List.mem_cons_self
    cases run with
    | root => omega
    | redirect _ _ _ _ hit rest =>
      rw [l] at rest
      obtain ⟨ys,zs,e,size,valid,stop,result,hn⟩ := ih (frame.advance hb lt) rest
      refine ⟨p :: ys,zs,by rw [e]; rfl,by simp [size],?_,stop,result,hn⟩
      intro s hs
      rcases List.mem_cons.mp hs with rfl | hs
      · exact d.symm.trans hit
      exact valid s hs
    | done _ _ _ stop eq hn =>
      refine ⟨[],p :: ps,rfl,rfl,by simp,?_,eq,hn⟩
      intro s ss e
      obtain ⟨rfl,rfl⟩ := List.cons.inj e
      exact fun bad => (stop.resolve_left (Nat.ne_of_gt pos)) (d.trans bad)
    | direct | split => omega

private theorem cut (path : Path a f p ps) (hb : b < 2)
    (longer : ∀ s ∈ ps, arc a s b ≠ 0 → len a s < len a (arc a s b))
    (frame : Scan a t f b ps) (run : Walk f b out next t p 0 i r) :
    ∃ xs rest, ps = xs ++ rest ∧ xs.length = i ∧ (∀ s ∈ xs, arc a s b = 0) ∧
      Finish a (paint t b f xs) f b out next r rest := by
  induction path generalizing t i r with
  | nil =>
    cases run with
    | root eq hn => exact ⟨[], [], rfl, rfl, by simp, .root eq hn rfl⟩
    | install | direct | split | redirect | done => omega
  | @cons p ps pos old lt tail ih =>
    obtain ⟨l,d⟩ := frame.reads p List.mem_cons_self
    cases run with
    | root => omega
    | install _ _ miss rest =>
      rw [l] at rest
      obtain ⟨xs,ys,e,size,valid,stop⟩ :=
        ih (fun s hs => longer s (List.mem_cons_of_mem _ hs)) (frame.advance hb lt) rest
      refine ⟨p :: xs,ys,by rw [e]; rfl,by simp [size],?_,stop⟩
      intro s hs
      rcases List.mem_cons.mp hs with rfl | hs
      · exact d.symm.trans miss
      exact valid s hs
    | direct _ _ hit lo hi test eq hn =>
      rw [frame.lengths p old, frame.lengths _ hi] at test
      exact ⟨[],_,rfl,rfl,by simp,.direct (hit.symm.trans d) lo hi test eq hn rfl⟩
    | split _ _ hit lo hi test _ rest =>
      rw [frame.lengths p old, frame.lengths _ hi] at test
      have long := longer p List.mem_cons_self (by omega)
      rw [d.symm.trans hit] at long
      have path := Path.cons pos old lt tail
      obtain ⟨ys,zs,e,size,valid,stop,result,hn⟩ :=
        red_cut path hb lo (frame.reads.split hb path long) rest
      exact ⟨[],_,rfl,rfl,by simp,.split (hit.symm.trans d) lo hi (by omega)
        e size valid stop result hn⟩
    | redirect | done => omega

theorem Path.effects (path : Path a f last ps)
    (longer : ∀ s ∈ ps, arc a s b ≠ 0 → len a s < len a (arc a s b))
    (e : Extension a last f b out next i r) :
    ∃ xs rest, ps = xs ++ rest ∧ xs.length = i ∧ (∀ s ∈ xs, arc a s b = 0) ∧
      Finish a (prepared a last f b xs) f b out next r rest :=
  cut path e.binary longer (Scan.start path e.binary) e.walk

private theorem paint_effect (a : Table) (b v : Nat) (xs : List Nat) :
    Array.WriteEffect a (paint a b v xs) (fun k x =>
      if k ∈ xs.map (fun p => 4*p+2+b) then v else x) :=
  Array.WriteEffect.scatter a (fun p => 4*p+2+b) xs v

@[simp] theorem paint_size (xs : List Nat) (v : Nat) :
    (paint a b v xs).size = a.size :=
  (paint_effect a b v xs).size

/-- Both non-edge cells are preserved by a whole scan. -/
theorem paint_fixed (xs : List Nat) (v s : Nat) (hb : b < 2) :
    len (paint a b v xs) s = len a s ∧ link (paint a b v xs) s = link a s := by
  unfold len link
  constructor <;> apply (paint_effect a b v xs).frame <;> intro x <;> apply if_neg
  all_goals
    rintro hit
    obtain ⟨p, _, eq⟩ := List.mem_map.mp hit
    omega

theorem paint_arc (xs : List Nat) (v s d : Nat) (hb : b < 2) (hd : d < 2)
    (room : 4*s+3 < a.size) :
    arc (paint a b v xs) s d = if s ∈ xs ∧ d = b then v else arc a s d := by
  have hit : 4*s+2+d ∈ xs.map (fun p => 4*p+2+b) ↔ s ∈ xs ∧ d = b := by
    constructor
    · intro mem
      obtain ⟨p, hp, eq⟩ := List.mem_map.mp mem
      exact ⟨(show p = s by omega) ▸ hp, by omega⟩
    · rintro ⟨hs, rfl⟩
      exact List.mem_map.mpr ⟨s, hs, rfl⟩
  simpa only [hit] using (paint_effect a b v xs).read (4*s+2+d) (by omega) 0

/-- Project a single composed effect to the fields of a valid row. -/
private theorem observe {u : Nat → Nat → Nat} (effect : Array.WriteEffect a t u)
    (s d : Nat) (hd : d < 2) (room : 4*s+3 < a.size) :
    len t s = u (4*s) (len a s) ∧ link t s = u (4*s+1) (link a s) ∧
    arc t s d = u (4*s+2+d) (arc a s d) :=
  ⟨effect.read _ (by omega) 0, effect.read _ (by omega) 0, effect.read _ (by omega) 0⟩

/-- What an old row contains when the program reads the clone source. -/
theorem prepared_old (xs : List Nat) (s d : Nat) (hb : b < 2) (hd : d < 2)
    (old : s < f) (cap : 4*(f+2) ≤ a.size) :
    let t := prepared a last f b xs
    len t s = len a s ∧ link t s = link a s ∧
    arc t s d = if s ∈ xs ∧ d = b then f else arc a s d := by
  unfold prepared
  dsimp only
  rw [(paint_fixed _ _ _ hb).1, (paint_fixed _ _ _ hb).2,
    paint_arc _ _ _ _ hb hd (by simp [put]; omega)]
  unfold len link arc
  simp (disch := omega) only [away, and_self]

/-- The fresh state starts with two empty arcs, including after installs. -/
theorem prepared_new (xs : List Nat) (d : Nat) (hd : d < 2)
    (skip : f ∉ xs) (e : Extension a last f b out next i r) :
    len (prepared a last f b xs) f = len a last + 1 ∧
    arc (prepared a last f b xs) f d = 0 := by
  have cap := e.capacity
  unfold prepared
  rw [(paint_fixed _ _ _ e.binary).1,
    paint_arc _ _ _ _ e.binary hd (by simp [put]; omega), if_neg (by simp [skip])]
  have init := Array.WriteEffect.single a (4*f) (len a last+1)
  exact ⟨(init.read (4*f) (by omega) 0).trans (if_pos rfl),
    (away (by omega : 4*f ≠ 4*f+2+d)).trans (e.spare _ (by omega) (by omega))⟩

/-- Root and direct returns only assign the fresh link. -/
theorem final_link (v s d : Nat) (hd : d < 2) (hs : s ≤ f) (cap : 4*(f+2) ≤ t.size) :
    let u := put t (4*f+1) v
    len u s = len t s ∧ link u s = (if s = f then v else link t s) ∧
    arc u s d = arc t s d := by
  have row := observe (Array.WriteEffect.single t (4*f+1) v) s d hd (by omega)
  simpa (disch := omega) only [if_neg, show 4*s+1 = 4*f+1 ↔ s = f by omega] using row

/-- Old rows and fresh keep both arcs through cloning, before redirects.
Both changed links are made explicit. -/
theorem clone_lower (s d : Nat) (hd : d < 2) (hs : s ≤ f) (cap : 4*(f+2) ≤ t.size) :
    let u := clone t f p q
    len u s = len t s ∧ link u s = (if s = f ∨ s = q then f+1 else link t s) ∧
    arc u s d = arc t s d := by
  have row := observe (clone_effect t f p q) s d hd (by omega)
  simp (disch := omega) only [if_neg] at row
  refine ⟨row.1, row.2.1.trans ?_, row.2.2⟩
  split_ifs <;> omega

/-- Clone row as read back after the two link mutations. -/
theorem clone_top (d : Nat) (hd : d < 2) (old : q < f) (cap : 4*(f+2) ≤ t.size) :
    let u := clone t f p q
    len u (f+1) = len t p + 1 ∧ link u (f+1) = link t q ∧
    arc u (f+1) d = arc t q d := by
  have row := observe (clone_effect t f p q) (f+1) d hd (by omega)
  rcases (show d = 0 ∨ d = 1 by omega) with rfl | rfl <;>
    simpa (disch := omega) only [if_neg, if_pos] using row

/-- Exactly the split branch's six writes followed by the second scan. -/
def splitTable (a : Table) (last f b p q : Nat) (xs ys : List Nat) :=
  paint (clone (prepared a last f b xs) f p q) b (f+1) ys

/-- The same redirect footprint applies to old rows and both newly allocated rows. -/
private theorem redirected_row (xs ys : List Nat) (s d : Nat) (hd : d < 2) (hs : s ≤ f+1)
    (e : Extension a last f b out next i r) :
    let t := clone (prepared a last f b xs) f p q
    let u := splitTable a last f b p q xs ys
    len u s = len t s ∧ link u s = link t s ∧
    arc u s d = if s ∈ ys ∧ d = b then f+1 else arc t s d := by
  let t := prepared a last f b xs
  have size : 4*(f+2) ≤ t.size := by simpa [t, prepared, put] using e.capacity
  have room : 4*s+3 < (clone t f p q).size := by
    rw [(clone_effect t f p q).size]
    omega
  have fixed := paint_fixed (a := clone t f p q) ys (f+1) s e.binary
  exact ⟨fixed.1, fixed.2, paint_arc ys (f+1) s d e.binary hd room⟩

/-- Read the clone in the completed table. In particular a prior install
on q in column b is copied, even though q is not redirected. -/
theorem split_copy (xs ys : List Nat) (d : Nat) (hd : d < 2)
    (hp : p < f) (hq : q < f) (skip : f+1 ∉ ys)
    (e : Extension a last f b out next i r) :
    let u := splitTable a last f b p q xs ys
    len u (f+1) = len a p + 1 ∧ link u (f+1) = link a q ∧
    arc u (f+1) d = if q ∈ xs ∧ d = b then f else arc a q d := by
  have row := clone_top (t := prepared a last f b xs) (p := p) d hd hq
    (by simpa [prepared, put] using e.capacity)
  have source := prepared_old (last := last) xs q d e.binary hd hq e.capacity
  have parent := prepared_old (last := last) xs p d e.binary hd hp e.capacity
  simpa only [skip, false_and, if_false, row, source, parent] using
    redirected_row (p := p) (q := q) xs ys (f+1) d hd le_rfl e

private theorem split_lower (xs ys : List Nat) (s d : Nat) (hd : d < 2) (hs : s ≤ f)
    (e : Extension a last f b out next i r) :
    let t := prepared a last f b xs
    let u := splitTable a last f b p q xs ys
    len u s = len t s ∧ link u s = (if s = f ∨ s = q then f+1 else link t s) ∧
    arc u s d = if s ∈ ys ∧ d = b then f+1 else arc t s d := by
  have row := clone_lower (t := prepared a last f b xs) (p := p) (q := q) s d hd hs
    (by simpa [prepared, put] using e.capacity)
  simpa only [row] using redirected_row (p := p) (q := q) xs ys s d hd (by omega) e

/-- Every old row, on or off the path, after the entire split. -/
theorem split_old (xs ys : List Nat) (s d : Nat) (hd : d < 2) (hs : s < f)
    (e : Extension a last f b out next i r) :
    let u := splitTable a last f b p q xs ys
    len u s = len a s ∧ link u s = (if s = q then f+1 else link a s) ∧
    arc u s d = if s ∈ ys ∧ d = b then f+1 else
      if s ∈ xs ∧ d = b then f else arc a s d := by
  have old := prepared_old (last := last) xs s d e.binary hd hs e.capacity
  simpa only [old, Nat.ne_of_lt hs, false_or] using
    split_lower (p := p) (q := q) xs ys s d hd (Nat.le_of_lt hs) e

theorem split_fresh (xs ys : List Nat) (d : Nat) (hd : d < 2)
    (skip : f ∉ xs) (skip' : f ∉ ys) (e : Extension a last f b out next i r) :
    let u := splitTable a last f b p q xs ys
    len u f = len a last + 1 ∧ link u f = f+1 ∧ arc u f d = 0 := by
  have fresh := prepared_new xs d hd skip e
  simpa only [fresh, skip', false_and, if_false, eq_self, true_or, if_true] using
    split_lower (p := p) (q := q) xs ys f d hd le_rfl e

end Complexity.Language.Examples.SuffixAutomaton.Bridge

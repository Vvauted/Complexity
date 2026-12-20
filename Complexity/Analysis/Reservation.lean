import Init

/-!
# Sequential capacity reservations

All quantities are additional units relative to entry. Only retained growth
shifts the start of the next operation. These bounds require separate evidence
that each operation respects its reservation.
-/

namespace Complexity

/-- Bounds on growth at exit and maximum additional capacity required during use. -/
structure Reservation where
  retained : Nat
  peak : Nat
  le_peak : retained ≤ peak

namespace Reservation

/-- No additional capacity. -/
def empty : Reservation := ⟨0, 0, Nat.le_refl _⟩

/-- Keep the entire reservation. -/
def keep (n : Nat) : Reservation := ⟨n, n, Nat.le_refl _⟩

/-- Release all temporary capacity before the next operation. -/
def scratch (n : Nat) : Reservation := ⟨0, n, Nat.zero_le _⟩

/-- Reserve room for either stage, accounting for growth between stages. -/
def thenDo (a b : Reservation) : Reservation :=
  ⟨a.retained + b.retained, max a.peak (a.retained + b.peak),
    Nat.le_trans (Nat.add_le_add_left b.le_peak _) (Nat.le_max_right _ _)⟩

variable {α : Type _}

/-- Compose reservations in request order. -/
def summarize (cost : α → Reservation) : List α → Reservation
  | [] => empty
  | x :: xs => (cost x).thenDo (summarize cost xs)

@[simp] theorem empty_thenDo (a : Reservation) : empty.thenDo a = a := by
  simp [thenDo, empty]

@[simp] theorem thenDo_empty (a : Reservation) : a.thenDo empty = a := by
  simp [thenDo, empty, Nat.max_eq_left a.le_peak]

theorem thenDo_assoc (a b c : Reservation) :
    (a.thenDo b).thenDo c = a.thenDo (b.thenDo c) := by
  simp only [thenDo, Nat.add_assoc, Nat.max_assoc, Nat.add_max_add_left]

/-- Split a capacity check at the intermediate measure. -/
theorem thenDo_peak_le_iff {a b : Reservation} {start limit : Nat} :
    start + (a.thenDo b).peak ≤ limit ↔
      start + a.peak ≤ limit ∧ start + a.retained + b.peak ≤ limit := by
  simp only [thenDo, ← Nat.add_max_add_left, Nat.max_le, Nat.add_assoc]

@[simp] theorem keep_thenDo_keep (m n : Nat) :
    (keep m).thenDo (keep n) = keep (m + n) := by
  simp [thenDo, keep, Nat.max_eq_right (Nat.le_add_right m n)]

@[simp] theorem scratch_thenDo_scratch (m n : Nat) :
    (scratch m).thenDo (scratch n) = scratch (max m n) := by
  simp [thenDo, scratch]

variable (cost : α → Reservation)

@[simp] theorem summarize_nil : summarize cost [] = empty := rfl

@[simp] theorem summarize_cons (x : α) (xs : List α) :
    summarize cost (x :: xs) = (cost x).thenDo (summarize cost xs) := rfl

/-- Summaries may be computed independently for contiguous batches. -/
theorem summarize_append (xs ys : List α) :
    summarize cost (xs ++ ys) = (summarize cost xs).thenDo (summarize cost ys) := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, thenDo_assoc]

theorem summarize_retained (xs : List α) :
    (summarize cost xs).retained = (xs.map fun x => (cost x).retained).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [thenDo, ih]

/-- A conservative additive bound even when reservations overlap in space. -/
theorem summarize_peak_le_sum (xs : List α) :
    (summarize cost xs).peak ≤ (xs.map fun x => (cost x).peak).sum := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    simp only [summarize_cons, thenDo, List.map_cons, List.sum_cons, Nat.max_le]
    exact ⟨Nat.le_add_right _ _, Nat.add_le_add (cost x).le_peak ih⟩

/-- A common allowance for temporary use is needed only once, even when
each request also retains some capacity. -/
theorem summarize_peak_le_retained_add {xs : List α} {extra : Nat}
    (h : ∀ x ∈ xs, (cost x).peak ≤ (cost x).retained + extra) :
    (summarize cost xs).peak ≤ (summarize cost xs).retained + extra := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    rw [List.forall_mem_cons] at h
    simp only [summarize_cons, thenDo, Nat.max_le]
    constructor
    · exact Nat.le_trans h.1 (Nat.add_le_add_right (Nat.le_add_right _ _) _)
    · rw [Nat.add_assoc]
      exact Nat.add_le_add_left (ih h.2) _

variable (size : α → Nat)

/-- Keeping every request makes peak and retained growth exactly additive. -/
@[simp] theorem summarize_keep (xs : List α) :
    summarize (fun x => keep (size x)) xs = keep (xs.map size).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]

@[simp] theorem summarize_keep_eq (xs : List Nat) :
    summarize keep xs = keep xs.sum := by
  simpa using summarize_keep id xs

/-- A scratch batch leaves no retained growth for the following batch. -/
@[simp] theorem summarize_scratch (xs : List α) :
    summarize (fun x => scratch (size x)) xs = scratch ((xs.map size).foldr max 0) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]

@[simp] theorem summarize_scratch_eq (xs : List Nat) :
    summarize scratch xs = scratch (xs.foldr max 0) := by
  simpa using summarize_scratch id xs

/-- A scratch schedule fits precisely when every request fits individually. -/
theorem summarize_scratch_peak_le_iff {xs : List α} {bound : Nat} :
    (summarize (fun x => scratch (size x)) xs).peak ≤ bound ↔
      ∀ x ∈ xs, size x ≤ bound := by
  induction xs with
  | nil => simp [empty]
  | cons x xs ih =>
    simp only [summarize_cons, thenDo, scratch, Nat.zero_add, Nat.max_le,
      List.forall_mem_cons]
    exact and_congr_right fun _ => ih

/-- A uniform per-request peak yields an additive worst-case envelope. -/
theorem summarize_peak_le_length_mul {xs : List α} {bound : Nat}
    (h : ∀ x ∈ xs, (cost x).peak ≤ bound) :
    (summarize cost xs).peak ≤ xs.length * bound := by
  apply Nat.le_trans (summarize_peak_le_sum cost xs)
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.forall_mem_cons] at h
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul,
      Nat.add_comm (xs.length * bound)]
    exact Nat.add_le_add h.1 (ih h.2)

end Reservation
end Complexity

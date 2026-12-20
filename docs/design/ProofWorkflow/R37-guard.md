# R37 measured guard boundary

## Freeze

R37 boundary role, evidence reuse and control flow within the 25/25/20/15/10/5
reference. Work on the measured continuation alone. No external invocation,
callee price, launch or time budget assumption. Use the same typed body, heap,
word ranges and index disjunction throughout. The author supplies a real
contents observation at the returned heap. Both successors do a real read.
The comparison costs 4, loads cost 5, Nat returns cost 4, and the two jumps
cost 3 and 2. Infer both arms before checking the uniform envelope of 16.
In each branch reject the other index bound, then derive the selected one.
Compare default resume plus local simplification with opt-in resume.
No client inspections or helper lemmas.

### First baseline submission

```lean
      price = 4 + max (5 + 4 + 3) (5 + 4 + 2) := by
  refine ⟨?price, ?run, ?cost⟩
  case run =>
    arena_resume as i heap post fits
    all_goals
      rename_i guard
      simp at guard
    · fail_if_success have : pivot < values.size := by omega
      have h : i < values.size := by omega
      exact ArenaReturns.read (post.1.read h) viewFits (small i h) (ArenaReturns.ret (small i h))
    · fail_if_success have : i < values.size := by omega
      have h : pivot < values.size := by omega
      exact ArenaReturns.read (post.1.read h) viewFits (small pivot h) (ArenaReturns.ret (small pivot h))
  case cost => rfl
```

### First failures

The named price goal did not unify at the first binding.

```text
docs/ComplexityDocs/Verification/MeasuredGuards.lean:41:4: error: Tactic `apply` failed: could not unify the conclusion of the term
  ArenaReturns ?program ?w ?limit ?depth (Stmt.letPrim ?value ?next) ?entry ?cursor ?last (primCodeSize ?value + ?bound)
with the goal
  ArenaReturns program w limit depth
    (Stmt.letPrim (Prim.lt (Atom.var Var.here) (Atom.var Var.here.there))
      (Stmt.ite (Atom.var Var.here)
        (Stmt.read (Atom.var Var.here.there.there.there) (Atom.var Var.here.there) (Stmt.ret (Atom.var Var.here)))
        (Stmt.read (Atom.var Var.here.there.there.there) (Atom.var Var.here.there.there)
          (Stmt.ret (Atom.var Var.here)))))
    (State.cons i { locals := Env.cons pivot (Env.cons xs Env.empty), heap := heap }) cursor cursor ?price

Note: The full type of the term is
  ∀ {signatures : List Signature} {program : Program signatures} {Γ : List Ty} {result : Ty} {entry : State Γ}
    {w limit depth cursor last bound : ℕ} {τ : Ty} {value : Prim Γ τ} {next : Stmt signatures (τ :: Γ) result},
    PrimFits w entry.locals value →
      ArenaReturns program w limit depth next (State.cons (value.eval entry.locals) entry) cursor last bound →
        ArenaReturns program w limit depth (Stmt.letPrim value next) entry cursor last (primCodeSize value + bound)

signatures : List Signature
program : Program signatures
w limit depth cursor pivot : ℕ
xs : Buffer CellTy.nat
values : Array ℕ
pivotFits : pivot < 2 ^ w
viewFits : xs.length < 2 ^ w
small : ∀ (k : ℕ) (hk : k < values.size), values[k] < 2 ^ w
i : ℕ
heap : Heap
post : xs.Contents heap values ∧ (i < values.size ∨ pivot < values.size)
fits : ValueFits w i
callFact✝¹ : xs.Contents heap values
callFact✝ : i < values.size ∨ pivot < values.size
⊢ ArenaReturns program w limit depth
    (Stmt.letPrim (Prim.lt (Atom.var Var.here) (Atom.var Var.here.there))
      (Stmt.ite (Atom.var Var.here)
        (Stmt.read (Atom.var Var.here.there.there.there) (Atom.var Var.here.there) (Stmt.ret (Atom.var Var.here)))
        (Stmt.read (Atom.var Var.here.there.there.there) (Atom.var Var.here.there.there)
          (Stmt.ret (Atom.var Var.here)))))
    (State.cons i { locals := Env.cons pivot (Env.cons xs Env.empty), heap := heap }) cursor cursor ?price
```

Changing the first line to `refine' ⟨_, ?run, ?cost⟩` produced exactly the
same diagnostic with both occurrences of `?price` replaced by `?m.132`.
Using `apply Exists.intro`, then `constructor` and bullets instead of the
two named cases, let the rules fill the price. With the same plain
`simp at guard`, both positive index proofs then failed.

```text
docs/ComplexityDocs/Verification/MeasuredGuards.lean:47:37: error: omega could not prove the goal:
a possible counterexample may satisfy the constraints
  e ≥ 0
  d ≥ 0
  d - e ≥ 0
  c ≥ 0
  b ≥ 0
  b - e ≤ -1
  a - b ≥ 1
  a - c ≥ 1
where
 a := ↑2 ^ w
 b := ↑pivot
 c := ↑xs.length
 d := ↑i
 e := ↑values.size
docs/ComplexityDocs/Verification/MeasuredGuards.lean:50:41: error: omega could not prove the goal:
a possible counterexample may satisfy the constraints
  e ≥ 0
  d ≥ 0
  d - e ≥ 1
  c ≥ 0
  b ≥ 0
  b - d ≥ 0
  a - b ≥ 1
  a - c ≥ 1
where
 a := ↑2 ^ w
 b := ↑pivot
 c := ↑xs.length
 d := ↑values.size
 e := ↑i
```

Inserting `have : i < pivot := by assumption` and
`have : pivot ≤ i := by assumption` respectively before the refusal checks
worked. The shorter baseline instead adds `Value` to the local simp set.
This passed without either restatement. Only indentation and wrapping
changed for the final baseline.

### Frozen baseline and replay protocol

```lean
  apply Exists.intro
  constructor
  · arena_resume as i heap post fits
    all_goals
      rename_i guard
      simp [Value] at guard
    · fail_if_success have : pivot < values.size := by omega
      have h : i < values.size := by omega
      exact ArenaReturns.read (post.1.read h) viewFits (small i h)
        (ArenaReturns.ret (small i h))
    · fail_if_success have : i < values.size := by omega
      have h : pivot < values.size := by omega
      exact ArenaReturns.read (post.1.read h) viewFits (small pivot h)
        (ArenaReturns.ret (small pivot h))
  · rfl
```

Remove only the three lines beginning with `all_goals`, add `+guards`
to the same invocation, compare the exact same obligations. For separate
refusal runs, strip the two `fail_if_success` wrappers, remove the
disjunction from the postcondition, or lower the true jump in the claimed
price from 3 to 2. These are checks against the original case, not revisions
of its contract.

## driver37a result

Baseline and first frozen replay passed. Synced the supplied .lake cache
only into the assigned r36-guard scratch after finishing the baseline.
Used `LEAN_NUM_THREADS=1` and one direct `lean -j2` at a time under the
shared second lock, with `-R docs` for the guide and separate stdin runs
for the imported theorem's axioms and controls.

```lean
  apply Exists.intro
  constructor
  · arena_resume +guards as i heap post fits
    · fail_if_success have : pivot < values.size := by omega
      have h : i < values.size := by omega
      exact ArenaReturns.read (post.1.read h) viewFits (small i h)
        (ArenaReturns.ret (small i h))
    · fail_if_success have : i < values.size := by omega
      have h : pivot < values.size := by omega
      exact ArenaReturns.read (post.1.read h) viewFits (small pivot h)
        (ArenaReturns.ret (small pivot h))
  · rfl
```

| Author work | Default | +guards |
| --- | ---: | ---: |
| Proof lines including two refusals | 15 | 12 |
| Proof lines excluding refusals | 13 | 10 |
| Manual guard normalization blocks | 1 across both arms | 0 |
| Extra simp hints | 1 (`Value`) | 0 |
| Postcondition projections / positive index proofs | 2 / 2 | 2 / 2 |
| Explicit read / return rule uses | 2 / 2 | 2 / 2 |
| Price annotations on branches / private adapters | 0 / 0 | 0 / 0 |
| Residual goals after resume | 2 reads | 2 reads |

No reordering or changes to arguments, conditions, word ranges, arithmetic
or price. The four names in the resume invocation remain. There is one
six-line statement definition and no additional proof helpers. In both
cases the author introduces one open Nat witness and checks it by `rfl`.
The failed cheaper equality below prints both inferred read and return
terms under max. Each arm costs 9 before its jump. The maximum is 12,
with 4 more for the comparison. This is an upper bound, with no claim that
16 is minimal. The author still provides the pivot and descriptor ranges,
cell ranges and the callee's actual observations, then uses each branch
fact with the disjunction. No full call or source result theorem here.

### Refusal diagnostics

One stdin run concatenated the three variants of the frozen guide proof
before the final prose edit. The first removes the two wrappers, the second
deletes ` ∧ (i < values.size ∨ pivot < values.size)`, and the third replaces
`5 + 4 + 3` by `5 + 4 + 2`. Each uses a fresh namespace. Exit 1 as expected.
The second also rejected the old projections on the now smaller postcondition.

```text
<stdin>:42:39: error: omega could not prove the goal:
a possible counterexample may satisfy the constraints
  e ≥ 0
  d ≥ 0
  d - e ≤ -1
  c ≥ 0
  b ≥ 0
  b - d ≥ 1
  b - e ≥ 0
  a - b ≥ 1
  a - c ≥ 1
where
 a := ↑2 ^ w
 b := ↑pivot
 c := ↑xs.length
 d := ↑i
 e := ↑values.size
<stdin>:46:35: error: omega could not prove the goal:
a possible counterexample may satisfy the constraints
  e ≥ 0
  d ≥ 0
  d - e ≥ 0
  c ≥ 0
  b ≥ 0
  b - d ≤ 0
  b - e ≤ -1
  a - b ≥ 1
  a - c ≥ 1
where
 a := ↑2 ^ w
 b := ↑pivot
 c := ↑xs.length
 d := ↑i
 e := ↑values.size
<stdin>:94:37: error: omega could not prove the goal:
a possible counterexample may satisfy the constraints
  e ≥ 0
  d ≥ 0
  d - e ≥ 0
  c ≥ 0
  b ≥ 0
  b - d ≥ 1
  a - b ≥ 1
  a - c ≥ 1
where
 a := ↑2 ^ w
 b := ↑pivot
 c := ↑xs.length
 d := ↑i
 e := ↑values.size
<stdin>:95:31: error(lean.projNonPropFromProp): Invalid projection: Cannot project a value of non-propositional type
  Array (CellValue CellTy.nat)
from the expression
  post
which has propositional type
  xs.Contents heap values
<stdin>:98:41: error: omega could not prove the goal:
a possible counterexample may satisfy the constraints
  e ≥ 0
  d ≥ 0
  c ≥ 0
  b ≥ 0
  b - d ≤ 0
  b - e ≥ 0
  a - b ≥ 1
  a - c ≥ 1
where
 a := ↑2 ^ w
 b := ↑pivot
 c := ↑xs.length
 d := ↑i
 e := ↑values.size
<stdin>:99:31: error(lean.projNonPropFromProp): Invalid projection: Cannot project a value of non-propositional type
  Array (CellValue CellTy.nat)
from the expression
  post
which has propositional type
  xs.Contents heap values
<stdin>:152:4: error: Tactic `rfl` failed: The left-hand side
  primCodeSize (Prim.lt (Atom.var Var.here) (Atom.var Var.here.there)) +
    max (readCodeSize + (2 * fieldCount Ty.nat + 2) + 3) (readCodeSize + (2 * fieldCount Ty.nat + 2) + 2)
is not definitionally equal to the right-hand side
  4 + max (5 + 4 + 2) (5 + 4 + 2)

case h.right
signatures : List Signature
program : Program signatures
w limit depth cursor pivot : ℕ
xs : Buffer CellTy.nat
values : Array ℕ
pivotFits : pivot < 2 ^ w
viewFits : xs.length < 2 ^ w
small : ∀ (k : ℕ) (hk : k < values.size), values[k] < 2 ^ w
⊢ primCodeSize (Prim.lt (Atom.var Var.here) (Atom.var Var.here.there)) +
      max (readCodeSize + (2 * fieldCount Ty.nat + 2) + 3) (readCodeSize + (2 * fieldCount Ty.nat + 2) + 2) =
    4 + max (5 + 4 + 2) (5 + 4 + 2)
```

A second stdin run first checked the original Boolean hypotheses by adding
`have : decide (i < pivot) = true := by assumption` and the corresponding
`false` check before the two controls in the valid replay. Both succeeded.
It then repeated the no-coverage variant with `post.read` in place of
`post.1.read`. Only the two missing bounds failed (exit 1).

```text
<stdin>:96:37: error: omega could not prove the goal:
a possible counterexample may satisfy the constraints
  e ≥ 0
  d ≥ 0
  d - e ≥ 0
  c ≥ 0
  b ≥ 0
  b - d ≥ 1
  a - b ≥ 1
  a - c ≥ 1
where
 a := ↑2 ^ w
 b := ↑pivot
 c := ↑xs.length
 d := ↑i
 e := ↑values.size
<stdin>:100:41: error: omega could not prove the goal:
a possible counterexample may satisfy the constraints
  e ≥ 0
  d ≥ 0
  c ≥ 0
  b ≥ 0
  b - d ≤ 0
  b - e ≥ 0
  a - b ≥ 1
  a - c ≥ 1
where
 a := ↑2 ^ w
 b := ↑pivot
 c := ↑xs.length
 d := ↑i
 e := ↑values.size
```

### Verification and limits

Final prose change only. Guide compiled cleanly after the edit. Independent
`#print axioms` on `readSmaller_bound` after baseline, first replay and final
check reported `[propext, Classical.choice, Quot.sound]` each time. No
aggregate build. The guide tests one comparison with two reachable reads.

### Impossible arm (driver37a, stdin only)

In the r36-guard scratch, pipe the guide with these substitutions to
`flock "$HOME/.complexity-loop-second.lock" lean -j2 --stdin` using the same
environment. Compare `.lt (.var .here) (.var .here)`, drop `pivotFits` and
replace the disjunction by `pivot < values.size` for the live read. Keep
`arena_resume +guards` and the false arm. Replace the true arm with

```lean
    · have dead : False := Nat.lt_irrefl i (by assumption)
      exact dead.elim
```

First trying `have dead : False := by assumption` failed at 56:30.
The original Boolean equality and `i < i` were present. The proof above
passed with the original price equality and final `rfl`, which can fill
the price by unification. Replace just that equality by `True` and `rfl`
by `trivial` to remove this constraint. Lean then rejected `dead.elim` at
57:12 (“don't know how to synthesize implicit argument `C`”) and reported
an unsolved `yesRun` read at 56:6 with price `?m.175 …`.

With the equality still removed, replace `exact dead.elim` by
`have h : i < values.size := dead.elim` and restore the original true-arm
`exact ArenaReturns.read …` lines. This passed with the same three axioms.
Contradiction alone leaves the price open. This tests elaboration only.
It says nothing about charging an unexecuted read or the tightest bound.

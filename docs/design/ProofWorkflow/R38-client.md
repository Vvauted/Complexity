# R38 recursive client

## Frozen question

Count the copies of a given key at the end of a prefix of a borrowed
natural-number buffer. On an empty prefix return zero. Otherwise read its
last cell. A mismatch returns zero immediately. A match recurses on the
shorter prefix and adds one *after* the call. No copied array or second
source implementation is involved.

Fix arbitrary array contents, key and prefix length. The actual view must
have those contents on the entry heap and the prefix must fit. Bound
internal call depth by the number of matching trailing cells and work by
a constant for stopping plus one linear term per match, including actual
compiler call overhead. The bounds must distinguish equal-length inputs
with different last cells. In particular, an immediate mismatch has depth
zero at any positive prefix length. Preserve the successful execution
and the same precondition throughout. Check source totality and the result
separately without a budget.

Before trying a new driver, check independent cost and depth inductions and
a single induction proving their conjunction with the existing rules.
Compare all three on this problem, including auxiliary code and open leaves.
Use no example-specific tactics. The program author owns this client only.

## First baseline failures

The declaration, generated equation and independent `count_eval` proof
checked on the first attempt. The first cost and depth scripts both tried
`rintro heap ⟨hk, hn, seen, fits⟩` followed by `subst target n`. Here are the
original diagnostics from the two inductions before any resource proof edits.

```text
Examples/Language/WorkDepth.lean:65:4: error: Tactic `subst` failed: did not find equation for eliminating 'target'

case zero
values : Array ℕ
key len : ℕ
xs : Buffer CellTy.nat
target n : ℕ
heap : Heap
hk : (Env.cons xs (Env.cons target (Env.cons n Env.empty))).tail.head = key
hn : (Env.cons xs (Env.cons target (Env.cons n Env.empty))).tail.tail.head = 0
seen : Buffer.Contents (Env.cons xs (Env.cons target (Env.cons n Env.empty))).head heap values
fits : (Env.cons xs (Env.cons target (Env.cons n Env.empty))).tail.tail.head ≤ values.size
⊢ StmtCostBound program (program.body countId)
    { locals := Env.cons xs (Env.cons target (Env.cons n Env.empty)), heap := heap } (core (run values key 0))
Examples/Language/WorkDepth.lean:72:4: error: Tactic `subst` failed: did not find equation for eliminating 'target'

case succ
values : Array ℕ
key len i : ℕ
ih : FunctionCostBound program countId (input values key i) fun x x_1 => core (run values key i) + 2
xs : Buffer CellTy.nat
target n : ℕ
heap : Heap
hk : (Env.cons xs (Env.cons target (Env.cons n Env.empty))).tail.head = key
hn : (Env.cons xs (Env.cons target (Env.cons n Env.empty))).tail.tail.head = i + 1
seen : Buffer.Contents (Env.cons xs (Env.cons target (Env.cons n Env.empty))).head heap values
fits : (Env.cons xs (Env.cons target (Env.cons n Env.empty))).tail.tail.head ≤ values.size
⊢ StmtCostBound program (program.body countId)
    { locals := Env.cons xs (Env.cons target (Env.cons n Env.empty)), heap := heap } (core (run values key (i + 1)))
Examples/Language/WorkDepth.lean:94:4: error: Tactic `subst` failed: did not find equation for eliminating 'target'

case zero
values : Array ℕ
key len : ℕ
xs : Value (Ty.buffer CellTy.nat)
target n : Value Ty.nat
heap : Heap
hk : (Env.cons xs (Env.cons target (Env.cons n Env.empty))).tail.head = key
hn : (Env.cons xs (Env.cons target (Env.cons n Env.empty))).tail.tail.head = 0
seen : Buffer.Contents (Env.cons xs (Env.cons target (Env.cons n Env.empty))).head heap values
fits : (Env.cons xs (Env.cons target (Env.cons n Env.empty))).tail.tail.head ≤ values.size
⊢ StmtDepthBound program (program.body countId)
    { locals := Env.cons xs (Env.cons target (Env.cons n Env.empty)), heap := heap } (run values key 0)
Examples/Language/WorkDepth.lean:99:4: error: Tactic `subst` failed: did not find equation for eliminating 'target'

case succ
values : Array ℕ
key len i : ℕ
ih : FunctionDepthBound program countId (input values key i) fun x x_1 => run values key i
xs : Value (Ty.buffer CellTy.nat)
target n : Value Ty.nat
heap : Heap
hk : (Env.cons xs (Env.cons target (Env.cons n Env.empty))).tail.head = key
hn : (Env.cons xs (Env.cons target (Env.cons n Env.empty))).tail.tail.head = i + 1
seen : Buffer.Contents (Env.cons xs (Env.cons target (Env.cons n Env.empty))).head heap values
fits : (Env.cons xs (Env.cons target (Env.cons n Env.empty))).tail.tail.head ≤ values.size
⊢ StmtDepthBound program (program.body countId)
    { locals := Env.cons xs (Env.cons target (Env.cons n Env.empty)), heap := heap } (run values key (i + 1))
```

The repair simplifies `Env.tail_cons` and `Env.head_cons` before substitution.
With that fixed, `decide` rejected the open base comparison and `by_cases`
inserted implicit execution parameters into the two statement predicates.
Simplifying the zero case and using `rcases eq_or_ne values[i] key` kept the
whole statements. The first structural attempt used `have read := seen.read hi`.
Here are the two residual comparisons on a mismatch, verbatim.

```text
Examples/Language/WorkDepth.lean:87:6: error: unsolved goals
case succ.inr.budget
values : Array ℕ
key len i : ℕ
ih : FunctionCostBound program countId (input values key i) fun x x_1 => core (run values key i) + 2
xs : Buffer CellTy.nat
heap : Heap
seen : xs.Contents heap values
fits : i + 1 ≤ values.size
hi : i < values.size
read : heap.read xs i = Except.ok values[i]
hit : values[i] ≠ key
⊢ 4 + max 7 (8 + (5 + (4 + max (?m.536 + 3) 6)) + 2) ≤ 29
Examples/Language/WorkDepth.lean:114:6: error: unsolved goals
case succ.inr.capacity
values : Array ℕ
key len i : ℕ
ih : FunctionDepthBound program countId (input values key i) fun x x_1 => run values key i
xs : Value (Ty.buffer CellTy.nat)
heap : Heap
seen : Buffer.Contents xs heap values
fits : i + 1 ≤ values.size
hi : i < values.size
read : heap.read xs i = Except.ok values[i]
hit : values[i] ≠ key
⊢ ?m.500 = 0
```

The call in the hypothetical matching branch remained open. The two read
equations had indices `i` and `i + 1 - 1`. Writing the first equation at
the second, definitionally equal index let the existing passes eliminate
this branch. The recursive premise retained `i + 1 - 1 = i`, the actual
contents and the smaller prefix bound. The key equality already simplified.
The first attempts at packaging this premise had one extra and then one
missing `rfl`. This bookkeeping matters equally for both resources.

## Conjunction controls

The two standalone inductions and the direct conjunction checked on the
first run of their final scripts. The direct conjunction used `all_goals`
to share the text of the read and branch proof, even though Lean still had
two statement goals. A second conjunction with one actual statement-level
case analysis required a private body introduction. Its first diagnostics
were as follows.

```text
Examples/Language/WorkDepth.lean:167:6: error: unsolved goals
case left.budget
values : Array ℕ
key len : ℕ
xs : Buffer CellTy.nat
heap : Heap
seen : xs.Contents heap values
fits : 0 ≤ values.size
⊢ 4 + (2 * fieldCount signatures[0].result + 2 + 3) ≤ 29
Examples/Language/WorkDepth.lean:181:20: error: omega could not prove the goal:
a possible counterexample may satisfy the constraints
  f ≥ 2
  e ≥ 0
  d ≥ 0
  c ≥ 0
  b ≥ 0
  a ≥ 0
  a - b ≥ 1
where
 a := ↑values.size
 b := ↑i
 c := ↑key
 d := ↑(run values key i) * ↑(callCost program 0 0 + 36)
 e := ↑(callCost program 0 0)
 f := ↑(fieldCount signatures[0].result)
Examples/Language/WorkDepth.lean:181:20: error: omega could not prove the goal:
a possible counterexample may satisfy the constraints
  e ≥ 0
  d ≥ 0
  d - e ≥ 1
  c ≥ 2
  b ≥ 0
  a ≥ 0
  a - b ≥ 1
where
 a := ↑values.size
 b := ↑i
 c := ↑(fieldCount signatures[0].result)
 d := ↑key
 e := ↑values[i]
```

The generated result type was still a signature projection in this proof.
A local definitional equality for its field count suffices.

## Frozen baselines

The module used only `Complexity.Language.Syntax` and
`Complexity.Computability.Ram.Compiler.Language.DepthTactic` at this point.
The following scripts share the exact program, `run`, `core`, `input`,
variables and `count_eval` in the checked client. To replay, put the scripts
after `count_eval` inside `namespace WorkDepth` with those two imports.
The shared theorem proves success, the mathematical result and unchanged
heap by induction on the length. It consumes only the observed contents
and prefix bound. No resource proof is needed for that induction.

For all the resource proofs the only premises are equality to the specified
key and length, observed contents on the actual entry heap and a fitting
prefix. The key, prefix size and contents array are arbitrary. The stop
budget is 29 core instructions, sufficient for both empty and mismatching
prefixes. Each match adds 36 plus the compiler's `callCost program countId 0`.
The 36 includes the recursive wrapper's two steps. The current function's
wrapper adds two more to the final bound. The structural proofs check the
comparisons, including this split via `callCost_eq_add`. Depth counts one
for the recursive call, zero for its continuation. Work and depth need
separate inequalities.

The independent proofs use two inductions. The shorter conjunction uses
one induction but splits the two goals before introducing the arguments.
The third proof uses `pairOfBody` to introduce a common statement argument.
Its base comparison closes by computation after rewriting `run`. The local
`fieldCount` conversion must reach every occurrence, including the two
possible returns in the mismatch estimate. Converting only one occurrence
left the mismatch comparison open.

All four resource theorems and the helper checked together before syncing
driver A. The baseline compilation produced no diagnostics.

```lean
theorem workBound :
    FunctionCostBound program countId (input values key len)
      (fun _ _ => core (run values key len) + 2) := by
  induction len <;> ram_source_cost_intro (xs target n) <;>
    rintro heap ⟨hk, hn, seen, fits⟩ <;>
    simp only [Env.tail_cons, Env.head_cons] at hk hn seen fits <;>
    subst target n
  case zero =>
    apply StmtCostBound.mono
    · ram_source_cost_step
    · simp [core, run, primCodeSize, fieldCount]
  case succ i ih =>
    have hi : i < values.size := fits
    have read : heap.read xs (i + 1 - 1) = .ok values[i] := seen.read hi
    rw [run, Array.getElem?_eq_getElem hi]
    rcases eq_or_ne values[i] key with hit | hit
    · apply StmtCostBound.mono
      · ram_source_cost_step using ih
        exact ⟨rfl, seen, Nat.le_of_lt hi⟩
      · rw [callCost_eq_add]
        simp [hit, core, Nat.add_mul, primCodeSize, readCodeSize, fieldCount]
        omega
    · apply StmtCostBound.mono
      · ram_source_cost_step
      · simp [hit, core, primCodeSize, readCodeSize, fieldCount]

theorem depthBound :
    FunctionDepthBound program countId (input values key len)
      (fun _ _ => run values key len) := by
  induction len <;> ram_source_depth_intro (xs target n) <;>
    rintro heap ⟨hk, hn, seen, fits⟩ <;>
    simp only [Env.tail_cons, Env.head_cons] at hk hn seen fits <;>
    subst target n
  case zero =>
    ram_source_depth_step
  case succ i ih =>
    have hi : i < values.size := fits
    have read : heap.read xs (i + 1 - 1) = .ok values[i] := seen.read hi
    rw [run, Array.getElem?_eq_getElem hi]
    rcases eq_or_ne values[i] key with hit | hit
    · apply StmtDepthBound.mono
      · ram_source_depth_step using ih
        exact ⟨rfl, seen, Nat.le_of_lt hi⟩
      · simp [hit]
    · apply StmtDepthBound.mono
      · ram_source_depth_step
      · simp [hit]

theorem joint :
    FunctionCostBound program countId (input values key len)
      (fun _ _ => core (run values key len) + 2) ∧
    FunctionDepthBound program countId (input values key len)
      (fun _ _ => run values key len) := by
  induction len <;> constructor <;>
    (first | ram_source_cost_intro (xs target n) | ram_source_depth_intro (xs target n)) <;>
    rintro heap ⟨hk, hn, seen, fits⟩ <;>
    simp only [Env.tail_cons, Env.head_cons] at hk hn seen fits <;>
    subst target n
  · apply StmtCostBound.mono
    · ram_source_cost_step
    · simp [core, run, primCodeSize, fieldCount]
  · ram_source_depth_step
  all_goals
    rename_i i ih
    have hi : i < values.size := fits
    have read : heap.read xs (i + 1 - 1) = .ok values[i] := seen.read hi
    rw [run, Array.getElem?_eq_getElem hi]
    rcases eq_or_ne values[i] key with hit | hit
    all_goals
      first
      | apply StmtCostBound.mono
        · ram_source_cost_step using ih.1
          all_goals exact ⟨rfl, seen, Nat.le_of_lt hi⟩
        · try rw [callCost_eq_add]
          simp [hit, core, Nat.add_mul, primCodeSize, readCodeSize, fieldCount]
          all_goals omega
      | apply StmtDepthBound.mono
        · ram_source_depth_step using ih.2
          all_goals exact ⟨rfl, seen, Nat.le_of_lt hi⟩
        · simp [hit]

private theorem pairOfBody {len : Nat}
    (body : ∀ (xs : Buffer .nat) (heap : Heap), xs.Contents heap values → len ≤ values.size →
      StmtCostBound program (program.body countId) ⟨count_args xs key len, heap⟩
        (core (run values key len)) ∧
      StmtDepthBound program (program.body countId) ⟨count_args xs key len, heap⟩
        (run values key len)) :
    FunctionCostBound program countId (input values key len)
      (fun _ _ => core (run values key len) + 2) ∧
    FunctionDepthBound program countId (input values key len)
      (fun _ _ => run values key len) := by
  constructor <;>
    (first | ram_source_cost_intro (xs target n) | ram_source_depth_intro (xs target n)) <;>
    rintro heap ⟨hk, hn, seen, fits⟩ <;>
    simp only [Env.tail_cons, Env.head_cons] at hk hn seen fits <;>
    subst target n
  · exact (body xs heap seen fits).1
  · exact (body xs heap seen fits).2

theorem paired :
    FunctionCostBound program countId (input values key len)
      (fun _ _ => core (run values key len) + 2) ∧
    FunctionDepthBound program countId (input values key len)
      (fun _ _ => run values key len) := by
  induction len <;> apply pairOfBody <;> intro xs heap seen fits
  case zero =>
    constructor
    · apply StmtCostBound.mono
      · ram_source_cost_step
      · rw [run]
        decide
    · ram_source_depth_step
  case succ i ih =>
    have hi : i < values.size := fits
    have read : heap.read xs (i + 1 - 1) = .ok values[i] := seen.read hi
    rw [run, Array.getElem?_eq_getElem hi]
    rcases eq_or_ne values[i] key with hit | hit
    all_goals
      constructor
      · apply StmtCostBound.mono
        · ram_source_cost_step using ih.1
          all_goals exact ⟨rfl, seen, Nat.le_of_lt hi⟩
        · try rw [callCost_eq_add]
          repeat (conv_lhs => pattern fieldCount _; change 1)
          simp [hit, core, Nat.add_mul, primCodeSize, readCodeSize]
          all_goals omega
      · apply StmtDepthBound.mono
        · ram_source_depth_step using ih.2
          all_goals exact ⟨rfl, seen, Nat.le_of_lt hi⟩
        · simp [hit]
```

## Frozen A, first attempt

I replaced the structural import with the assigned `WorkDepthTactic` import
and replaced only the resource scripts. I expected one recursive premise
after the read, followed by the two comparisons. A second premise remained.
The rewrite intended for the work comparison therefore targeted the depth
precondition. The base case and mismatch also exposed the field-count
projection seen with the shared body baseline. This was the first script.

```lean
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
    · simp [core, run, primCodeSize, fieldCount]
    · simp [run]
  case succ i ih =>
    have hi : i < values.size := fits
    have read : heap.read xs (i + 1 - 1) = .ok values[i] := seen.read hi
    rw [run, Array.getElem?_eq_getElem hi]
    rcases eq_or_ne values[i] key with hit | hit
    · ram_source_bounds_step using [ih]
      · exact ⟨rfl, seen, Nat.le_of_lt hi⟩
      · rw [callCost_eq_add]
        simp [hit, core, Nat.add_mul, primCodeSize, readCodeSize, fieldCount]
        omega
      · simp [hit]
    · ram_source_bounds_step
      · simp [hit, core, primCodeSize, readCodeSize, fieldCount]
      · simp [hit]
```

The original Lean output follows, including the downstream comparison errors.

```text
Examples/Language/WorkDepth.lean:68:4: error: unsolved goals
case budget
values : Array ℕ
key len : ℕ
xs : Value (Ty.buffer CellTy.nat)
heap : Heap
seen : Buffer.Contents xs heap values
fits : 0 ≤ values.size
⊢ 4 + (2 * fieldCount signatures[0].result + 2 + 3) ≤ 29
Examples/Language/WorkDepth.lean:77:12: error: Tactic `rewrite` failed: Did not find an occurrence of the pattern
  callCost ?program ?fn ?bodySteps
in the target expression
  i + 1 - 1 = i ∧ xs.Contents heap values ∧ i + 1 - 1 ≤ values.size

case inl.h.depth.body.body.body.body.body.body.hpre
values : Array ℕ
key len i : ℕ
ih :
  FunctionWorkDepth program countId (input values key i) (fun x x_1 => core (run values key i) + 2) fun x x_1 =>
    run values key i
xs : Buffer CellTy.nat
heap : Heap
seen : xs.Contents heap values
fits : i + 1 ≤ values.size
hi : i < values.size
read : heap.read xs (i + 1 - 1) = Except.ok values[i]
hit : values[i] = key
value✝ : ℕ
a✝ : heap.read xs (i + 1 - 1) = Except.ok value✝
⊢ i + 1 - 1 = i ∧ xs.Contents heap values ∧ i + 1 - 1 ≤ values.size
Examples/Language/WorkDepth.lean:80:6: error: unsolved goals
case inl.budget
values : Array ℕ
key len i : ℕ
ih :
  FunctionWorkDepth program countId (input values key i) (fun x x_1 => core (run values key i) + 2) fun x x_1 =>
    run values key i
xs : Value (Ty.buffer CellTy.nat)
heap : Heap
seen : Buffer.Contents xs heap values
fits : i + 1 ≤ values.size
hi : i < values.size
read : heap.read xs (i + 1 - 1) = Except.ok values[i]
hit : values[i] = key
⊢ primCodeSize (Prim.eq (Atom.var Var.here.there.there) (Atom.nat 0)) +
      (primCodeSize (Prim.sub (Atom.var Var.here.there.there.there) (Atom.nat 1)) +
          (readCodeSize +
            (primCodeSize (Prim.eq (Atom.var Var.here) (Atom.var Var.here.there.there.there.there)) +
              (callCost program 0 (core (run values key i) + 2) +
                  (primCodeSize (Prim.add (Atom.var Var.here) (Atom.nat 1)) +
                    (2 * fieldCount signatures[0].result + 2)) +
                3))) +
        2) ≤
    core (run values key i + 1)
Examples/Language/WorkDepth.lean:75:4: error: unsolved goals
case inl.capacity
values : Array ℕ
key len i : ℕ
ih :
  FunctionWorkDepth program countId (input values key i) (fun x x_1 => core (run values key i) + 2) fun x x_1 =>
    run values key i
xs : Value (Ty.buffer CellTy.nat)
heap : Heap
seen : Buffer.Contents xs heap values
fits : i + 1 ≤ values.size
hi : i < values.size
read : heap.read xs (i + 1 - 1) = Except.ok values[i]
hit : values[i] = key
⊢ max (run values key i + 1) 0 ≤ if some values[i] = some key then run values key i + 1 else 0
Examples/Language/WorkDepth.lean:82:6: error: unsolved goals
case inr.budget
values : Array ℕ
key len i : ℕ
ih :
  FunctionWorkDepth program countId (input values key i) (fun x x_1 => core (run values key i) + 2) fun x x_1 =>
    run values key i
xs : Value (Ty.buffer CellTy.nat)
heap : Heap
seen : Buffer.Contents xs heap values
fits : i + 1 ≤ values.size
hi : i < values.size
read : heap.read xs (i + 1 - 1) = Except.ok values[i]
hit : values[i] ≠ key
⊢ 4 +
      max (2 * fieldCount signatures[0].result + 2 + 3)
        (8 + (5 + (4 + (2 * fieldCount signatures[0].result + 2 + 2))) + 2) ≤
    29
Examples/Language/WorkDepth.lean:68:37: warning: This simp argument is unused:
  fieldCount

Hint: Omit it from the simp argument list.
  simp [core, run, primCodeSize,̵ ̵f̵i̵e̵l̵d̵C̵o̵u̵n̵t̵]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
Examples/Language/WorkDepth.lean:82:53: warning: This simp argument is unused:
  fieldCount

Hint: Omit it from the simp argument list.
  simp [hit, core, primCodeSize, readCodeSize,̵ ̵f̵i̵e̵l̵d̵C̵o̵u̵n̵t̵]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
```

## Checked A

The two stop comparisons simplify to closed numerical goals after reducing
the model. The hit comparison needs the same field-count conversion as
the body-level control. This is the complete accepted resource script.

```lean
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
      all_goals try exact ⟨rfl, seen, Nat.le_of_lt hi⟩
      · rw [callCost_eq_add]
        conv_lhs => pattern fieldCount _; change 1
        simp [hit, core, Nat.add_mul, primCodeSize, readCodeSize]
        omega
      · simp [hit]
    · ram_source_bounds_step
      · simp only [Option.some.injEq, if_neg hit]
        decide
      · simp [hit]
```

A direct Lean check in the assigned WSL scratch passed with the frozen A
cache. A separate stdin check accepted both projections, the model on
empty, all-hit, partial-hit and first-miss prefixes, and rejected the
precondition for a wrong key or an oversized prefix by proving its negation.
Independent `#print axioms` for `WorkDepth.count_eval` and `WorkDepth.bounds`
each reported only `propext`, `Classical.choice`, `Quot.sound`.

For the measurement I replaced the single `all_goals try exact` with
two explicit `· exact ⟨rfl, seen, Nat.le_of_lt hi⟩` bullets in an isolated
replay. It passed. Inspection of the four goals after the matching step
gave the following two preconditions followed by work and depth comparisons.

```text
case inl.h.cost.body.body.body.body.body.body.hpre
values : Array ℕ
key len i : ℕ
ih :
  FunctionWorkDepth program countId (input values key i) (fun x x_1 => core (run values key i) + 2) fun x x_1 =>
    run values key i
xs : Buffer CellTy.nat
heap : Heap
seen : xs.Contents heap values
fits : i + 1 ≤ values.size
hi : i < values.size
read : heap.read xs (i + 1 - 1) = Except.ok values[i]
hit : values[i] = key
value✝ : ℕ
a✝ : heap.read xs (i + 1 - 1) = Except.ok value✝
⊢ i + 1 - 1 = i ∧ xs.Contents heap values ∧ i + 1 - 1 ≤ values.size

case inl.h.depth.body.body.body.body.body.body.hpre
values : Array ℕ
key len i : ℕ
ih :
  FunctionWorkDepth program countId (input values key i) (fun x x_1 => core (run values key i) + 2) fun x x_1 =>
    run values key i
xs : Buffer CellTy.nat
heap : Heap
seen : xs.Contents heap values
fits : i + 1 ≤ values.size
hi : i < values.size
read : heap.read xs (i + 1 - 1) = Except.ok values[i]
hit : values[i] = key
value✝ : ℕ
a✝ : heap.read xs (i + 1 - 1) = Except.ok value✝
⊢ i + 1 - 1 = i ∧ xs.Contents heap values ∧ i + 1 - 1 ≤ values.size
```

Both judgments depend on the same entry heap and view. Each traversal
introduces its own read value and success equation. Here the premise can
be proved from the common prefix of the contexts. Its equality holds by
reduction, its contents are the entry observation, and the recursive
prefix fits by transitivity. The key equality was simplified by the
existing passes. Neither traversal needed a callee postcondition for the
addition after return. A runs two structural passes and leaves two copies
of the recursive premise, even though the batch-closing line appears once.

## Frozen B

After all A checks, I synced the assigned B cache into the same private
scratch under the build lock. The **unchanged** A module compiled first.
Its batch-closing line accepted either number of matching premises.
I then replayed the unchanged explicit A control with two identical bullets.
The first failure was on the second bullet. It reached the work comparison
instead of another recursive premise. These were the original diagnostics.

```text
<stdin>:26:14: error: Invalid `⟨...⟩` notation: The expected type
  (primCodeSize (Prim.eq (Atom.var Var.here.there.there) (Atom.nat 0)) +
        (primCodeSize (Prim.sub (Atom.var Var.here.there.there.there) (Atom.nat 1)) +
            (readCodeSize +
              (primCodeSize (Prim.eq (Atom.var Var.here) (Atom.var Var.here.there.there.there.there)) +
                (callCost program countId (core (run values key i) + 2) +
                    (primCodeSize (Prim.add (Atom.var Var.here) (Atom.nat 1)) +
                      (2 * fieldCount signatures[countId].result + 2)) +
                  3))) +
          2)).le
    (core (if some values[i] = some key then run values key i + 1 else 0))
has more than one constructor

Note: This notation can only be used when the expected type is an inductive type with a single constructor
<stdin>:27:12: error: Tactic `rewrite` failed: Did not find an occurrence of the pattern
  callCost ?program ?fn ?bodySteps
in the target expression
  max (run values key i + 1) 0 ≤ if some values[i] = some key then run values key i + 1 else 0

case inl.capacity
values : Array ℕ
key len i : ℕ
ih :
  FunctionWorkDepth program countId (input values key i) (fun x x_1 => core (run values key i) + 2) fun x x_1 =>
    run values key i
xs : Value (Ty.buffer CellTy.nat)
heap : Heap
seen : Buffer.Contents xs heap values
fits : i + 1 ≤ values.size
hi : i < values.size
read : heap.read xs (i + 1 - 1) = Except.ok values[i]
hit : values[i] = key
⊢ max (run values key i + 1) 0 ≤ if some values[i] = some key then run values key i + 1 else 0
<stdin>:31:6: error: No goals to be solved
```

The matching step now has exactly three goals. The remaining premise was

```text
case inl.h.cost.body.body.body.body.body.body.hpre
values : Array ℕ
key len i : ℕ
ih :
  FunctionWorkDepth program countId (input values key i) (fun x x_1 => core (run values key i) + 2) fun x x_1 =>
    run values key i
xs : Buffer CellTy.nat
heap : Heap
seen : xs.Contents heap values
fits : i + 1 ≤ values.size
hi : i < values.size
read : heap.read xs (i + 1 - 1) = Except.ok values[i]
hit : values[i] = key
value✝ : ℕ
a✝ : heap.read xs (i + 1 - 1) = Except.ok value✝
⊢ i + 1 - 1 = i ∧ xs.Contents heap values ∧ i + 1 - 1 ≤ values.size
```

The work and depth comparisons were unchanged. In particular, the full
context contains a read value and an equation depending on that value.
It is possible to abstract over both binders in this client. I replaced
A's `all_goals try exact ⟨rfl, seen, Nat.le_of_lt hi⟩` with the single
`· exact ⟨rfl, seen, Nat.le_of_lt hi⟩` in the public client. This amounts
to deleting just the second premise proof from the explicit control.

### Final B checks

The final module and a separate stdin replay of all controls passed under
the same lock with direct `lean -j2`, using the private pre-cached scratch.
The stdin run also rechecked all four old-interface resource proofs and
the private body rule above. Both axiom reports remained
`[propext, Classical.choice, Quot.sound]`. The following is the independent
control block from that replay.

```lean
import Examples.Language.WorkDepth
open WorkDepth WorkDepth.Trailing Complexity.Language Ram.LanguageCompiler
#print axioms WorkDepth.count_eval
#print axioms WorkDepth.bounds
variable (values : Array Nat) (key len : Nat)
example : FunctionCostBound program countId (input values key len)
    (fun _ _ => core (run values key len) + 2) :=
  (bounds values key len).cost
example : FunctionDepthBound program countId (input values key len)
    (fun _ _ => run values key len) :=
  (bounds values key len).depth
example : run #[9, 3, 3] 3 3 = 2 ∧ run #[3, 3, 9] 3 3 = 0 ∧
    run #[3, 3, 3] 3 3 = 3 ∧ run #[3, 3, 3] 3 0 = 0 := by decide
example (xs : Buffer .nat) (heap : Heap) (bad : values.size < len) :
    ¬ input values key len (count_args xs key len) heap := by
  exact fun h => (Nat.not_le.mpr bad) h.2.2.2
example (xs : Buffer .nat) (heap : Heap) (wrong : Nat) (bad : wrong ≠ key) :
    ¬ input values key len (count_args xs wrong len) heap := by
  exact fun h => bad h.1
example (xs : Buffer .nat) (heap next : Heap) (other : Array Nat)
    (entry : input values key len (count_args xs key len) heap)
    (changed : xs.Contents next other) (different : values ≠ other) :
    heap ≠ next ∧ ¬ input values key len (count_args xs key len) next := by
  have before : xs.Contents heap values := entry.2.2.1
  have moved : heap ≠ next := by
    rintro rfl
    exact different (before.unique changed)
  exact ⟨moved, fun h => different (Buffer.Contents.unique h.2.2.1 changed)⟩
example (i : Nat) : ¬ (max (run values key i + 1) 0 ≤ run values key i) := by omega
example (i : Nat) :
    ¬ (4 + (8 + (5 + (4 + (callCost program countId (core (run values key i) + 2) +
        (4 + (2 * 1 + 2)) + 3))) + 2) ≤ core (run values key i + 1) - 1) := by
  rw [callCost_eq_add]
  simp only [core, Nat.add_mul, Nat.one_mul]
  omega
```

The last two negations test the *structural comparisons*. They do not
establish semantic lower bounds. The changed-heap control uses uniqueness
of the observed contents to rule out reusing the precondition on a view
whose data changed. The negative input controls concern this particular
callee. The matching path exercises equal contexts up to the fresh read
binders. It does not by itself test arbitrary pairs of distinct telescopes.

## Comparison and remaining work

Counts use nonblank, noncomment lines, including theorem statements and
all resource-specific helpers. Add the same 37 lines to every row for
imports, namespace, opens, source program, three author definitions,
variables, independent source proof and namespace end. The structural
import differs. Count the split on the cell and the read transport by
the number of proof contexts where they are performed. An `all_goals`
block can print each operation once while running it twice. The resource
induction column excludes the one source induction common to every row.

| Resource proof | Lines | Inductions | Cell splits | Read transports | Recursive premises | Work / depth comparisons | Private helper lines |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Separate work and depth | 25 + 21 | 2 | 2 | 2 | 2 | 3 / 2 | 0 |
| Direct conjunction | 32 | 1 | 2 | 2 | 2 | 3 / 2 | 0 |
| Shared statement conjunction | 48 | 1 | 1 | 1 | 2 | 3 / 2 | 17 |
| Frozen A, batch closing | 28 | 1 | 1 | 1 | 2 | 3 / 3 | 0 |
| Frozen B, explicit closing | 28 | 1 | 1 | 1 | 1 | 3 / 3 | 0 |

The shared statement total is 31 lines plus 17 for the helper. The
explicit A replay would take 29 lines without its diagnostic command.
Both A and B run separate work and depth traversals. They add a zero-case
depth comparison which the original depth tactic solved directly. They
also require explicit simplification of the generated result field count
on a hit, as did the shared statement baseline. The independent and direct
conjunction proofs used the old cost introduction and ordinary `simp`.
The direct conjunction already achieved one induction with no private
helper. The improvement over that baseline is a single mathematical
case analysis and read transport, with one actual recursive premise in B.
The improvement over the shared statement proof includes removing the
private introduction. This comparison says nothing about elaboration time.

The author still chooses the suffix model, proves totality and heap
preservation, supplies the entry observation, fits the prefix, exposes the
actual read and proves both prices. In particular, a read fact written at
the mathematical predecessor needs alignment with the source subtraction.
The result is conditional on a realized execution. It neither establishes
word safety at an arbitrary width nor measures physical stack or heap words.
A useful next check would test normalization of a predecessor index in
both existing branch passes, without supplying any new read or alias fact.
The round concentrates on proof reuse, recursive control and calls within
the 25/25/20/15/10/5 planning reference.

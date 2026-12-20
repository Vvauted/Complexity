# R37 independent measured client

## Frozen design before replay

Use the typed source table directly with a length helper and a two-buffer
lookup. Call the helper on the first view. If the global index is below
the result, load from that view. Otherwise subtract the result and load
from the second view. Return the loaded natural. Permit overlapping views
and either view empty. Assume both contents and element ranges, descriptor
lengths and global index fitting the word, and an index below the sum of
the mathematical sizes. The program never forms this sum in a machine word.

Prove helper totality independently and measure its body. Use
`arena_call using` with both proofs, then the existing measured read and
return rules. Check both branch-local index arguments and reject the opposite
comparison. Without the sum bound the false case need not have a valid
offset. Check an undercharge against the same inferred price.

Expected helper body 2 + 4, plus 2 for initialization inside `callCost`.
Expected continuation 4 + max (5 + 4 + 3) (8 + 5 + 4 + 2) = 23.
Freeze branch order, arithmetic, contracts, heap, cursor and prices for replay.

## Checked and frozen control

The direct typed program uses two named Fin slots. Helper totality is two
proof lines, and its measured proof takes three. Both are public theorems.
There are no private adapters. The helper and caller each advertise one
numeric body bound. The caller also states the helper invocation argument.
Both proof bodies infer charges under `ArenaReturns.mono` and close the
comparison with reflexivity. No branch or continuation price is supplied
to a tactic. The successful caller proof before changing the driver was

```lean
  have size := left.size_eq
  apply ArenaReturns.mono
  · arena_call using (split_run xf), split_total
    all_goals simp [State.cons, Value, CellValue] at *
    · fail_if_success have : xs.length ≤ i := by omega
      have bound : i < a.size := by omega
      apply ArenaReturns.read
      · exact left.read bound
      · exact xf
      · exact leftSmall _ bound
      · apply ArenaReturns.ret
        exact leftSmall _ bound
    · fail_if_success have : i < xs.length := by omega
      fail_if_success have : i - xs.length < b.size := by clear inside; omega
      have bound : i - xs.length < b.size := by omega
      apply ArenaReturns.read
      · exact right.read bound
      · exact yf
      · exact rightSmall _ bound
      · apply ArenaReturns.ret
        exact rightSmall _ bound
  · exact Nat.le_refl _
```

The shared simplification costs one line across both branches. It normalizes
the entire goal and context. Neither branch has a hand-named guard.
Replay will add the flag and delete that line only. The three guarded checks
and temporary one-step price reduction stay the same.

## Frozen replay and price evidence

Synced only the assigned driver37a cache after the control passed.
The first replay passed. The only changes to the proof were

```diff
-  · arena_call using (split_run xf), split_total
-    all_goals simp [State.cons, Value, CellValue] at *
+  · arena_call +guards using (split_run xf), split_total
```

| Caller proof | Control | Frozen |
| --- | ---: | ---: |
| Physical body lines including three negative checks | 22 | 21 |
| Body lines excluding checks | 19 | 18 |
| Context-wide simplification lines | 1 | 0 |
| Named guard hypotheses supplied by author | 0 | 0 |
| Explicit size projections | 1 | 1 |
| Index proofs by omega | 2 | 2 |
| Read rules and return rules | 2 + 2 | 2 + 2 |
| Explicit per-branch price annotations | 0 | 0 |
| Unsolved goals | 0 | 0 |

The helper still costs 6 core steps. Both comparisons by reflexivity
confirm the original bound `callCost program splitSlot 8 + 23`, including
the 12-step true branch and the 19-step false branch under max. The
guard traversal saved one broad simplification. Both successful reads
still use contents, the global-to-local size equation and branch arithmetic.
Both read and return require the value range. The false path needs the
global bound even when the comparison is available. This checks a measured
body with fixed cursor and depth one. It does not publish a caller result
specification, external launch cost or proof of optimality.

All checks used a single direct `lean -j2` under the shared WSL lock with
`LEAN_NUM_THREADS=1`. The independent `#print axioms` outputs matched in
the successful control and first replay. Removed the audit commands for
the public file and checked the guarded version again.

```text
'MeasuredGuards.split_total' depends on axioms: [propext, Quot.sound]
'MeasuredGuards.split_run' depends on axioms: [propext, Classical.choice, Quot.sound]
'MeasuredGuards.lookup_run' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### Negative checks

For each version, temporarily removed all three `fail_if_success` prefixes
and lowered 23 to 22. Both converse comparisons and the inferred charge
failed. The failed converse can contaminate subsequent local proofs during
error recovery. For that reason a separate run removed only the prefix on
the missing-size check with the original price and both converse guards
intact. It failed at omega after `clear inside`. The price mismatch rejects
the reduced envelope for this derivation. It is not an execution lower bound.

<details><summary>Control</summary>

```text
Examples/Language/MeasuredGuards.lean:74:33: error: omega could not prove the goal:
a possible counterexample may satisfy the constraints
  g ≥ 0
  f ≥ 0
  e ≥ 0
  e - f ≤ -1
  e - f - g ≤ -1
  d ≥ 0
  c - d ≥ 1
  c - e ≥ 1
  c - f ≥ 1
where
 c := ↑2 ^ w
 d := ↑ys.length
 e := ↑i
 f := ↑a.size
 g := ↑b.size
Examples/Language/MeasuredGuards.lean:82:33: error: omega could not prove the goal:
a possible counterexample may satisfy the constraints
  g ≥ 0
  f ≥ 0
  e ≥ 0
  e - f ≥ 0
  e - f - g ≤ -1
  d ≥ 0
  c - d ≥ 1
  c - e ≥ 1
  c - f ≥ 1
where
 c := ↑2 ^ w
 d := ↑ys.length
 e := ↑i
 f := ↑a.size
 g := ↑b.size
Examples/Language/MeasuredGuards.lean:91:4: error: Type mismatch
  Nat.le_refl ?m.465
has type
  ?m.465 ≤ ?m.465
but is expected to have type
  callCost program splitSlot (6 + 2) +
      (primCodeSize (Prim.lt (Atom.var Var.here.there.there) (Atom.var Var.here)) +
        max (readCodeSize + (2 * fieldCount signatures[1].result + 2) + 3)
          (primCodeSize (Prim.sub (Atom.var Var.here.there.there.there) (Atom.var Var.here.there)) +
              (readCodeSize + (2 * fieldCount signatures[1].result + 2)) +
            2)) ≤
    callCost program splitSlot 8 + 22
```

</details>

<details><summary>Control without the size premise</summary>

```text
Examples/Language/MeasuredGuards.lean:83:56: error: omega could not prove the goal:
a possible counterexample may satisfy the constraints
  g ≥ 0
  f ≥ 0
  f - g ≥ 0
  e ≥ 0
  e + f ≥ 0
  d ≥ 0
  c - d ≥ 1
  c - e ≥ 1
  c - e - f ≥ 1
where
 c := ↑2 ^ w
 d := ↑ys.length
 e := ↑a.size
 f := ↑(i - xs.length)
 g := ↑b.size
```

</details>

<details><summary>Frozen</summary>

```text
Examples/Language/MeasuredGuards.lean:73:33: error: omega could not prove the goal:
a possible counterexample may satisfy the constraints
  g ≥ 0
  f ≥ 0
  e ≥ 0
  e - f ≤ -1
  e - f - g ≤ -1
  d ≥ 0
  c - d ≥ 1
  c - e ≥ 1
  c - f ≥ 1
where
 c := ↑2 ^ w
 d := ↑ys.length
 e := ↑i
 f := ↑a.size
 g := ↑b.size
Examples/Language/MeasuredGuards.lean:81:33: error: omega could not prove the goal:
a possible counterexample may satisfy the constraints
  g ≥ 0
  f ≥ 0
  e ≥ 0
  e - f ≥ 0
  e - f - g ≤ -1
  d ≥ 0
  c - d ≥ 1
  c - e ≥ 1
  c - f ≥ 1
where
 c := ↑2 ^ w
 d := ↑ys.length
 e := ↑i
 f := ↑a.size
 g := ↑b.size
Examples/Language/MeasuredGuards.lean:90:4: error: Type mismatch
  Nat.le_refl ?m.455
has type
  ?m.455 ≤ ?m.455
but is expected to have type
  callCost program splitSlot (6 + 2) +
      (primCodeSize (Prim.lt (Atom.var Var.here.there.there) (Atom.var Var.here)) +
        max (readCodeSize + (2 * fieldCount signatures[lookupSlot].result + 2) + 3)
          (primCodeSize (Prim.sub (Atom.var Var.here.there.there.there) (Atom.var Var.here.there)) +
              (readCodeSize + (2 * fieldCount signatures[lookupSlot].result + 2)) +
            2)) ≤
    callCost program splitSlot 8 + 22
```

</details>

<details><summary>Frozen without the size premise</summary>

```text
Examples/Language/MeasuredGuards.lean:82:56: error: omega could not prove the goal:
a possible counterexample may satisfy the constraints
  g ≥ 0
  f ≥ 0
  f - g ≥ 0
  e ≥ 0
  e + f ≥ 0
  d ≥ 0
  c - d ≥ 1
  c - e ≥ 1
  c - e - f ≥ 1
where
 c := ↑2 ^ w
 d := ↑ys.length
 e := ↑a.size
 f := ↑(i - xs.length)
 g := ↑b.size
```

</details>

A useful next step is sharing the payload range between the measured read
and immediate return. This is a call reuse and control-flow check within
the 25/25/20/15/10/5 planning reference.

## Baseline diagnostics

The first attempt failed during table and environment elaboration. Replaced
slot numerals with named finite indices, supplied the types of environment
cells and eta-expanded the impossible table tail. The second attempt could
not infer the primitive operands and price from direct term application.
The third used `apply`. It reached both effects but the helper's literal
price blocked unification and `simp [State.cons] at *` left the comparisons
unusable by omega. Return fits also needed explicit element proofs. Using
the helper's open price, adding Value and CellValue to the single simp and
supplying both return proofs succeeded. The first missing-premise check
warned about an unreachable tactic. Moved `clear inside` inside the local
proof and checked the resulting omega failure independently.

These are failed elaborations. Recovery output in them is not an audit of
an accepted declaration. The clean audit appears separately.

<details><summary>Baseline attempt 1</summary>

```text
Examples/Language/MeasuredGuards.lean:28:13: error(lean.synthInstanceFailed): failed to synthesize instance of type class
  OfNat (Fin signatures.length) 0
numerals are polymorphic in Lean, but the numeral `0` cannot be used in a context where the expected type is
  Fin signatures.length
due to the absence of the instance above

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
Examples/Language/MeasuredGuards.lean:36:6: error: Type mismatch
  Fin.elim0
has type
  Fin 0 → ?m.161
but is expected to have type
  (i : Fin [].length) → Stmt signatures signatures[i.succ.succ].params signatures[i.succ.succ].result
Examples/Language/MeasuredGuards.lean:39:44: error(lean.synthInstanceFailed): failed to synthesize instance of type class
  OfNat (Fin signatures.length) 0
numerals are polymorphic in Lean, but the numeral `0` cannot be used in a context where the expected type is
  Fin signatures.length
due to the absence of the instance above

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
Examples/Language/MeasuredGuards.lean:48:49: error(lean.synthInstanceFailed): failed to synthesize instance of type class
  OfNat (Fin signatures.length) 0
numerals are polymorphic in Lean, but the numeral `0` cannot be used in a context where the expected type is
  Fin signatures.length
due to the absence of the instance above

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
Examples/Language/MeasuredGuards.lean:49:13: error: Application type mismatch: The argument
  xs
has type
  Buffer CellTy.nat
but is expected to have type
  Value ?m.20
in the application
  Env.cons xs
Examples/Language/MeasuredGuards.lean:59:49: error(lean.synthInstanceFailed): failed to synthesize instance of type class
  OfNat (Fin signatures.length) 1
numerals are polymorphic in Lean, but the numeral `1` cannot be used in a context where the expected type is
  Fin signatures.length
due to the absence of the instance above

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
Examples/Language/MeasuredGuards.lean:61:24: error(lean.synthInstanceFailed): failed to synthesize instance of type class
  OfNat (Fin signatures.length) 0
numerals are polymorphic in Lean, but the numeral `0` cannot be used in a context where the expected type is
  Fin signatures.length
due to the absence of the instance above

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
Examples/Language/MeasuredGuards.lean:60:32: error: Application type mismatch: The argument
  ys
has type
  Buffer CellTy.nat
but is expected to have type
  Value ?m.91
in the application
  Env.cons ys
'MeasuredGuards.split_total' depends on axioms: [propext, sorryAx, Quot.sound]
Examples/Language/MeasuredGuards.lean:80:14: error(lean.unknownIdentifier): Unknown constant `split_run`
Examples/Language/MeasuredGuards.lean:81:14: error(lean.unknownIdentifier): Unknown constant `lookup_run`
```

</details>

<details><summary>Baseline attempt 2</summary>

```text
Examples/Language/MeasuredGuards.lean:53:29: error: Application type mismatch: The argument
  fits
has type
  xs.length < 2 ^ w
but is expected to have type
  PrimFits ?m.26 (State.locals ?m.25) ?m.33
in the application
  ArenaReturns.letPrim fits
Examples/Language/MeasuredGuards.lean:53:52: error: Application type mismatch: The argument
  fits
has type
  xs.length < 2 ^ w
but is expected to have type
  ValueFits ?m.40 (Atom.eval ?m.44 (State.cons (Prim.eval ?m.33 (State.locals ?m.25)) ?m.25).locals)
in the application
  ArenaReturns.ret fits
Examples/Language/MeasuredGuards.lean:66:9: error: don't know how to synthesize implicit argument `bound`
  @ArenaReturns.mono signatures program signatures[lookupSlot].params signatures[lookupSlot].result
    { locals := Env.cons xs (Env.cons i (Env.cons ys Env.empty)), heap := h } w limit 1 cursor cursor ?m.115
    (program.body lookupSlot) (callCost program splitSlot 8 + 23) ?m.118 ?m.119
context:
w limit cursor : ℕ
xs ys : Buffer CellTy.nat
h : Heap
i : ℕ
a b : Array ℕ
left : xs.Contents h a
right : ys.Contents h b
leftSmall : ∀ (j : ℕ) (hj : j < a.size), a[j] < 2 ^ w
rightSmall : ∀ (j : ℕ) (hj : j < b.size), b[j] < 2 ^ w
xf : xs.length < 2 ^ w
yf : ys.length < 2 ^ w
idx : i < 2 ^ w
inside : i < a.size + b.size
size : a.size = xs.length
⊢ ℕ
Examples/Language/MeasuredGuards.lean:64:45: error: unsolved goals
w limit cursor : ℕ
xs ys : Buffer CellTy.nat
h : Heap
i : ℕ
a b : Array ℕ
left : xs.Contents h a
right : ys.Contents h b
leftSmall : ∀ (j : ℕ) (hj : j < a.size), a[j] < 2 ^ w
rightSmall : ∀ (j : ℕ) (hj : j < b.size), b[j] < 2 ^ w
xf : xs.length < 2 ^ w
yf : ys.length < 2 ^ w
idx : i < 2 ^ w
inside : i < a.size + b.size
size : a.size = xs.length
⊢ ArenaReturns program w limit 1 (program.body lookupSlot)
    { locals := Env.cons xs (Env.cons i (Env.cons ys Env.empty)), heap := h } cursor cursor
    (callCost program splitSlot 8 + 23)
'MeasuredGuards.split_total' depends on axioms: [propext, Quot.sound]
'MeasuredGuards.split_run' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'MeasuredGuards.lookup_run' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
```

</details>

<details><summary>Baseline attempt 3</summary>

```text
Examples/Language/MeasuredGuards.lean:53:2: error: Tactic `apply` failed: could not unify the conclusion of `@ArenaReturns.letPrim`
  ArenaReturns ?program ?w ?limit ?depth (Stmt.letPrim ?value ?next) ?entry ?cursor ?last (primCodeSize ?value + ?bound)
with the goal
  ArenaReturns program w limit 0 (program.body splitSlot) { locals := Env.cons xs Env.empty, heap := h } cursor cursor 6

Note: The full type of `@ArenaReturns.letPrim` is
  ∀ {signatures : List Signature} {program : Program signatures} {Γ : List Ty} {result : Ty} {entry : State Γ}
    {w limit depth cursor last bound : ℕ} {τ : Ty} {value : Prim Γ τ} {next : Stmt signatures (τ :: Γ) result},
    PrimFits w entry.locals value →
      ArenaReturns program w limit depth next (State.cons (value.eval entry.locals) entry) cursor last bound →
        ArenaReturns program w limit depth (Stmt.letPrim value next) entry cursor last (primCodeSize value + bound)

w limit cursor : ℕ
xs : Buffer CellTy.nat
h : Heap
fits : xs.length < 2 ^ w
⊢ ArenaReturns program w limit 0 (program.body splitSlot) { locals := Env.cons xs Env.empty, heap := h } cursor cursor 6
Examples/Language/MeasuredGuards.lean:73:36: error: omega could not prove the goal:
a possible counterexample may satisfy the constraints
  g ≥ 0
  f ≥ 0
  e ≥ 0
  e - f ≥ 0
  e - f - g ≤ -1
  d ≥ 0
  c - d ≥ 1
  c - e ≥ 1
  c - f ≥ 1
where
 c := ↑2 ^ w
 d := ↑ys.length
 e := ↑i
 f := ↑a.size
 g := ↑b.size
Examples/Language/MeasuredGuards.lean:72:4: error: unsolved goals
case measured.tail.rest.yesRun.body.fits
w limit cursor : ℕ
xs ys : Buffer CellTy.nat
h : Heap
i : ℕ
a b : Array ℕ
left : xs.Contents h a
right : ys.Contents h b
leftSmall : ∀ (j : ℕ) (hj : j < a.size), a[j] < 2 ^ w
rightSmall : ∀ (j : ℕ) (hj : j < b.size), b[j] < 2 ^ w
xf : xs.length < 2 ^ w
yf : ys.length < 2 ^ w
idx : i < 2 ^ w
inside : i < a.size + b.size
size : a.size = xs.length
callFits✝ : xs.length < 2 ^ w
callPost✝ : True
a✝ : i < xs.length
bound : i < a.size
⊢ a[i] < 2 ^ w
Examples/Language/MeasuredGuards.lean:83:48: error: omega could not prove the goal:
a possible counterexample may satisfy the constraints
  g ≥ 0
  g ≤ 0
  f ≥ 0
  e ≥ 0
  e - f ≤ -1
  e - f - g ≤ -1
  d ≥ 0
  c - d ≥ 1
  c - e ≥ 1
  c - f ≥ 1
where
 c := ↑2 ^ w
 d := ↑ys.length
 e := ↑i
 f := ↑a.size
 g := ↑b.size
Examples/Language/MeasuredGuards.lean:79:4: error: unsolved goals
case measured.tail.rest.noRun.rest.body.fits
w limit cursor : ℕ
xs ys : Buffer CellTy.nat
h : Heap
i : ℕ
a b : Array ℕ
left : xs.Contents h a
right : ys.Contents h b
leftSmall : ∀ (j : ℕ) (hj : j < a.size), a[j] < 2 ^ w
rightSmall : ∀ (j : ℕ) (hj : j < b.size), b[j] < 2 ^ w
xf : xs.length < 2 ^ w
yf : ys.length < 2 ^ w
idx : i < 2 ^ w
inside : i < a.size + b.size
size : a.size = xs.length
callFits✝ : xs.length < 2 ^ w
callPost✝ : True
a✝ : xs.length ≤ i
bound : i - xs.length < b.size
⊢ b[i - xs.length] < 2 ^ w
'MeasuredGuards.split_total' depends on axioms: [propext, Quot.sound]
'MeasuredGuards.split_run' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'MeasuredGuards.lookup_run' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
```

</details>

<details><summary>Baseline attempt 4</summary>

```text
Examples/Language/MeasuredGuards.lean:82:8: warning: this tactic is never executed

Note: This linter can be disabled with `set_option linter.unreachableTactic false`
'MeasuredGuards.split_total' depends on axioms: [propext, Quot.sound]
'MeasuredGuards.split_run' depends on axioms: [propext, Classical.choice, Quot.sound]
'MeasuredGuards.lookup_run' depends on axioms: [propext, Classical.choice, Quot.sound]
```

</details>

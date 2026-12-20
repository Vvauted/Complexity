# R40 regression on a successful read

## Input freeze

Use only the public ReadBound import. One successful natural read on the
same heap and view yields a value below the half size. The reservation of
two halves fits in a word. The target has a different upper bound from the
universal contract. No writes, aliases, custom tactics or private adapters.

Freeze both proofs in `Examples/Language/ReadBoundIsolation.lean` before
running the old driver. Keep the sibling open without a focus bullet.
Remove each of the three independent premises in turn. The fallback must
recover the capacity premise cleared in the first alternative and use
ordinary arithmetic after specializing the contract. Compare kernel
acceptance and axiom dependencies using the same source under each driver.

## Old driver

Used the pre-existing assigned r36-guard WSL cache, with no driver sync.
One process at a time under `$HOME/.complexity-loop-second.lock`, with
`LEAN_NUM_THREADS=1` and the pinned Lake environment's LEAN_PATH. Direct
command inside the lock, after copying the module and creating its output
directory, was

```sh
lean -j2 -o .lake/build/lib/lean/Examples/Language/ReadBoundIsolation.olean Examples/Language/ReadBoundIsolation.lean
```

First run, exit 1. The three-line proof of `word_and` was unchanged throughout.
The first version of the independent fallback ended in

```lean
  first
  | clear room; read_bound
  | have h := indices i v loaded
    omega
```

```text
Examples/Language/ReadBoundIsolation.lean:28:8: error: (kernel) unknown constant 'Examples.Language.ReadBoundIsolation.word_and._proof_1_1'
Examples/Language/ReadBoundIsolation.lean:41:4: error: omega could not prove the goal:
a possible counterexample may satisfy the constraints
  c ≥ 0
  b ≥ 0
  a - 2*b ≥ 0
  a - c ≤ 0
where
 a := ↑2 ^ w
 b := ↑limit
 c := ↑v
```

Annotating just the local `h : v < limit` in the fallback let omega use
the specialized fact. The module still failed on the first proof.

```text
Examples/Language/ReadBoundIsolation.lean:28:8: error: (kernel) unknown constant 'Examples.Language.ReadBoundIsolation.word_and._proof_1_1'
Examples/Language/ReadBoundIsolation.lean:39:16: warning: 'read_bound' tactic does nothing

Note: This linter can be disabled with `set_option linter.unusedTactic false`
```

Grouped parentheses around the failed alternative produced the same
unused tactic warning. In a separate stdin control, replacing the first
proof's `read_bound` by the two typed arithmetic lines let the explicit
`first` fallback pass with the warning. Both control theorems had
`[propext, Quot.sound]`. The final fallback avoids repeating the same
failed search. Immediately after the third `fail_if_success` it needs
the restored room hypothesis, the read equation and the contract.

### Exact frozen proofs

```lean
variable {heap : Heap} {xs : Buffer .nat} {i v limit w : Nat}
  (loaded : heap.read xs i = .ok v)
  (indices : ∀ j x, heap.read xs j = .ok x → x < limit)
  (room : limit + limit ≤ 2 ^ w)

include loaded indices room

/-- Keep an unrelated goal open while the first goal uses arithmetic on a read. -/
theorem word_and (P : Prop) (keep : P) : v < 2 ^ w ∧ P := by
  constructor
  read_bound
  exact keep

/-- Each premise matters. A failed search must leave the fallback its capacity proof. -/
theorem word_fallback : v < 2 ^ w := by
  fail_if_success (clear loaded; read_bound)
  fail_if_success (clear indices; read_bound)
  fail_if_success (clear room; read_bound)
  have h : v < limit := indices i v loaded
  omega
```

The direct run failed at kernel checking, exit 1, without warnings.
No valid axiom report for the rejected declaration.

```text
Examples/Language/ReadBoundIsolation.lean:28:8: error: (kernel) unknown constant 'Examples.Language.ReadBoundIsolation.word_and._proof_1_1'
```

Controls via locked `lean -j2 --stdin` on the same file, without edits on disk.
The typed arithmetic control above with the final fallback passed cleanly.

```text
'Examples.Language.ReadBoundIsolation.word_and' depends on axioms: [propext, Quot.sound]
'Examples.Language.ReadBoundIsolation.word_fallback' depends on axioms: [propext, Quot.sound]
```

For each missing premise, isolate `word_fallback`, replace its whole body
by `clear loaded`, `clear indices` or `clear room`, followed by `read_bound`.
Concatenated under separate namespaces in that order, exit 1.

```text
<stdin>:31:2: error: read_bound needs a matching successful read, a prior bound and evidence for each intervening store
<stdin>:62:2: error: read_bound needs a matching successful read, a prior bound and evidence for each intervening store
<stdin>:93:2: error: read_bound needs a matching successful read, a prior bound and evidence for each intervening store
```

Keeping the actual `read_bound` and open sibling, changing only the first
conjunct to `v < limit` also passed (exit 0). The unused capacity premise
is expected in this direct-match control.

```text
<stdin>:28:0: warning: automatically included section variable(s) unused in theorem `Examples.Language.ReadBoundIsolation.word_and`:
  room
consider restructuring your `variable` declarations so that the variables are not in scope or explicitly omit them:
  omit room in theorem ...

Note: This linter can be disabled with `set_option linter.unusedSectionVars false`
'Examples.Language.ReadBoundIsolation.word_and' depends on axioms: [propext, Quot.sound]
'Examples.Language.ReadBoundIsolation.word_fallback' depends on axioms: [propext, Quot.sound]
```

The failure is specific here to asking for the larger derived bound.
This comparison does not establish which internal rollback lost a declaration.
The input to replay is the frozen module, including the three searches,
with no tactic hints, generated-name checks or private helpers.

## Frozen public source replay

Copied only `Complexity/Computability/Ram/Compiler/Language/Arena/ReadBound.lean`
with `rsync -aR` into the same scratch. Built it under the same lock with
`lean -j2 -o .lake/build/lib/lean/Complexity/Computability/Ram/Compiler/Language/Arena/ReadBound.olean Complexity/Computability/Ram/Compiler/Language/Arena/ReadBound.lean`
(exit 0, no diagnostics). Ran the identical direct command above on the
unchanged regression (exit 0, no diagnostics). A fresh locked Lean process
imported the resulting module. Its two `#print axioms` reports were

```text
'Examples.Language.ReadBoundIsolation.word_and' depends on axioms: [propext, Quot.sound]
'Examples.Language.ReadBoundIsolation.word_fallback' depends on axioms: [propext, Quot.sound]
```

| Probe | Old | Frozen source |
| --- | --- | --- |
| Derived word bound with open sibling | Kernel rejection at 28:8 | Accepted, sibling closed by `exact keep` |
| Manual arithmetic control with final fallback | Accepted | Accepted |
| Contract's exact bound with open sibling | Accepted, unused room | Same |
| Missing read, contract or room | Three rejections | Same three diagnostics and locations |
| Explicit typed `first` fallback with original main proof | Main proof rejected | Accepted, same deliberately unused tactic warning |
| First untyped fallback | Kernel error and arithmetic failure | Only the same arithmetic failure at 41:4 |

The direct-match, manual and missing-premise stdin outputs matched the
old outputs above verbatim. Also replayed the initial fallback variants
via stdin, retaining the original source lines. Here are the diagnostics
and audits, with exit codes per invocation. The last two controls are the
manual arithmetic variant with explicit fallback and the isolated fallback
with parentheses, respectively.

```text
BEGIN untyped
<stdin>:41:4: error: omega could not prove the goal:
a possible counterexample may satisfy the constraints
  c ≥ 0
  b ≥ 0
  a - 2*b ≥ 0
  a - c ≤ 0
where
 a := ↑2 ^ w
 b := ↑limit
 c := ↑v
END 1
BEGIN typed
<stdin>:39:16: warning: 'read_bound' tactic does nothing

Note: This linter can be disabled with `set_option linter.unusedTactic false`
'Examples.Language.ReadBoundIsolation.word_and' depends on axioms: [propext, Quot.sound]
'Examples.Language.ReadBoundIsolation.word_fallback' depends on axioms: [propext, Quot.sound]
END 0
BEGIN fallback40
<stdin>:40:16: warning: 'read_bound' tactic does nothing

Note: This linter can be disabled with `set_option linter.unusedTactic false`
'Examples.Language.ReadBoundIsolation.word_and' depends on axioms: [propext, Quot.sound]
'Examples.Language.ReadBoundIsolation.word_fallback' depends on axioms: [propext, Quot.sound]
END 0
BEGIN grouped40
<stdin>:34:17: warning: 'read_bound' tactic does nothing

Note: This linter can be disabled with `set_option linter.unusedTactic false`
'Examples.Language.ReadBoundIsolation.word_fallback' depends on axioms: [propext, Quot.sound]
END 0
```

The fix covers the independent read arithmetic failure here. No proof
shortening, change to the successful-read requirement or change to the
word bound. This checks sibling completion and rollback at the public
tactic boundary. It does not establish isolation for every speculative
path, store history or tactic. A separate check could put the same
arithmetic inside a prior-read obligation after a possible alias.

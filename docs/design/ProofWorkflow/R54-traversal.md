# R54 traversal realization probes

## Scope and method

Use the actual statement prefix through `boundedMap_realizable` in isolated
WSL scratch with the shared pinned path, the first exclusive build lock,
`LEAN_NUM_THREADS=1` and `lean -j2 TraversalCompiled.lean`. Import
`Complexity.Computability.Ram.Compiler.Language.CallInputs`. Leave all
statements, the source invariant, current read and helper contracts intact.
Record goals immediately after structural realization and before finishing.
Remove local Boolean and power bounds and the body's size lemma for the
first probe. Try each plain tactic independently with state restored.
The first diagnostic run intentionally left unsolved arithmetic. The
following are Lean's case names and targets in order.

## Guard

```text
case right.left
⊢ i < 2 ^ w ∧ xs.length < 2 ^ w
case right.right
⊢ (if i < xs.length then 1 else 0) < 2 ^ w
```

Both `ram_call_input` and `omega` solve the first from `indexFits` and
`lengthFits`. Neither solves the second directly. `split <;> omega`
succeeds without a Boolean helper. The true branch has a strictly larger
fitting length and the false branch has a fitting natural index.
`buffer_access` solves neither.

## Body

```text
case left
⊢ i < 2 ^ w
case right.left
⊢ i < 2 ^ w
case right.right.indexFits
⊢ i < 2 ^ w
case right.right.loaded
⊢ ∃ value, heap.read xs i = Except.ok value ∧ value < 2 ^ w
case right.right.body.nesting
⊢ 0 + 1 ≤ 1
case right.right.body.hfeasible
⊢ value✝ + 1 < 2 ^ w
case right.right.body.body.left
⊢ value✝ < 2 ^ w ∧ limit < 2 ^ w
case right.right.body.body.right.isTrue.indexFits
⊢ i < 2 ^ w
case right.right.body.body.right.isTrue.written
⊢ ∃ heap, finalHeap✝.write xs i value✝ = Except.ok heap
case right.right.body.body.right.isTrue.post.left
⊢ i < 2 ^ w ∧ 1 < 2 ^ w ∧ i + 1 < 2 ^ w
case right.right.body.body.right.isFalse.indexFits
⊢ i < 2 ^ w
case right.right.body.body.right.isFalse.written
⊢ ∃ heap, finalHeap✝.write xs i limit = Except.ok heap
case right.right.body.body.right.isFalse.post.left
⊢ i < 2 ^ w ∧ 1 < 2 ^ w ∧ i + 1 < 2 ^ w
```

* With `loaded` in scope, plain `buffer_access` solves exactly the read
  and both writes. The helper returns a fresh value and heap with
  `a✝¹ : value✝ = value✝¹ + 1 ∧ finalHeap✝ = heap`. The branches carry
  `value✝ ≤ limit` and `¬value✝ ≤ limit` respectively. Each post-store
  goal has the corresponding successful write to a fresh heap.
* Both `ram_call_input` and `omega` alone solve precisely nesting and
  comparison widths in this first body probe. The invariant is opaque
  to these attempts. Retaining `Buffer.MapPrefix.size_eq current` gives
  `size : contents.size = xs.length`. Together with `bound` and
  `lengthFits` this suffices for all index and update widths in the
  combined pass. No `EnvFits` goal calls for `ram_arguments`.
* With size restored, `buffer_access using loaded`, `ram_call_input`
  and `omega` tried in order leave just the following case.

```text
w : ℕ
hw : 0 < w
xs : Buffer CellTy.nat
limit : ℕ
contents : Array ℕ
i : ℕ
heap : Heap
current : invariant xs limit contents i heap
bound : i < contents.size
lengthFits : xs.length < 2 ^ w
limitFits : limit < 2 ^ w
incrementFits : contents[i] + 1 < 2 ^ w
size : contents.size = xs.length
value✝ : ℕ
a✝¹ : heap.read xs i = Except.ok value✝
a✝ : value✝ < 2 ^ w
⊢ value✝ + 1 < 2 ^ w
```

The displayed context is from the delayed-read probe. With the original
early read it also contains `loaded : heap.read xs i = Except.ok contents[i]`
just after `size`. With that early fact, the existing
`simp only [loaded, Except.ok.injEq] at *; omega` closes the case. The
fresh value's own width alone does not justify incrementing it.

## Order and evidence

Delaying `invariant_read xs limit contents current bound` until after
the structural step leaves the read, helper input and both writes after
the plain tactics. Introducing `loaded` on those leaves lets
`buffer_access using loaded` solve all three accesses. The same
context-wide simplification followed by arithmetic now fails on the
helper input. Lean reports `omega could not prove the goal` with distinct
variables for `contents[i]` and `value✝`. The following local proof
succeeded in this order.

```lean
rename_i value read fits
have same : value = contents[i] := Except.ok.inj (read.symm.trans loaded)
omega
```

A reusable solver can check that the two successful observations agree
on heap, buffer and index and expose this equality for arithmetic. It
must still require the observed successor range. The algorithm author
supplies the current unread-cell theorem and view-size relation.

## Function entry

```text
case body.left
⊢ 0 < 2 ^ w
case body.right
⊢ RealizationWP Implementation.program w 1
    (Implementation.boundedMap_loop1.Guard.while Implementation.boundedMap_loop1.Body)
    (fun finish =>
      RealizationWP Implementation.program w 1 (Stmt.ret Atom.unit) (fun x => False) (fun x x_1 => True) finish.tail)
    (fun value finish => True)
    (State.cons
      ((Prim.atom (Atom.nat 0)).eval { locals := Env.cons xs (Env.cons limit Env.empty), heap := heap✝ }.locals)
      { locals := Env.cons xs (Env.cons limit Env.empty), heap := heap✝ })
```

Both `ram_call_input` and `omega` solve the first goal before unpacking
the input. Neither solves the structural second goal. Plain
`buffer_access` solves neither. The context still has the contents and
two width facts packed under environment projections. Only the second
case needs the explicit loop contract, initial invariant, continuation
and impossible return argument.

Both the early-read proof and the delayed explicit equality proof exited
0 for the prefix. Lean warned that `hw` is unused in guard and body when
the Boolean helpers are omitted. Public width parameters remain unchanged.
These probes do not validate a new tactic or a migrated full module.

## Migration and full validation

The public `RealizationSafety` import supplies the access rules. The guard
uses `ram_source_safe` directly. The body passes
`invariant_read xs limit contents current bound` as a term in the hint
list after structural realization. There is no earlier local copy of the
observation. Both proofs keep the simple one-word range from `hw`. The
body still extracts the view-size equation. The author supplies the
source invariant, strict index bound, actual cell's increment range,
length and limit ranges and both helper contracts.

At function entry the same tactic discharges only the zero initializer's
width. The other case still explicitly uses the initial invariant and
loop proof. This avoids unpacking the contents for a scalar range goal.
The helper, loop proof, contracts, public statements, width and capacity
are unchanged. No private adapter was added.

The complete migrated `TraversalCompiled.lean` passed in the same locked
WSL setup without Lean warnings. Scratch-only `#print axioms` reported
`[propext, Quot.sound]` for `guard_realizable` and
`[propext, Classical.choice, Quot.sound]` for each of `body_realizable`,
`boundedMap_realizable` and `boundedMap_execute`.

## Evidence order and rejection controls

In a separate full-file check, `fail_if_success ram_source_safe` succeeded
on the actual `right.right.body.hfeasible` leaf before supplying the
observation. Introducing `loaded` there, after the generated read, and
running `Ram.LanguageCompiler.Tactic.closeBranchGuard` directly closed
the leaf. Anonymous scratch proofs also verified that the guard solver
closes the successor range with either chronological order of the two
successful reads. The earlier failure of context-wide simplification
does not require a special traversal rule.

Scratch controls used `fail_if_success` with a premise removed, then
closed the same target with the evidence restored. A missing match for
the actual read left the successor range open. Even a fitting read value
and two matching reads did not replace the successor range. A read
witness needed both a successful observation and the word range. A write
on a different heap could not reuse the supplied read until the heap
equality was available. The first control draft had two unused-variable
warnings. The final controls retained the value-width premise in the
paired conclusion and removed an irrelevant write-range parameter.
No controls or diagnostic commands were added to the example.

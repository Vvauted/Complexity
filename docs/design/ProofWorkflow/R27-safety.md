# R27 safety rules

## Dispatch contract

Import `Complexity.Computability.Ram.Compiler.Language.Arena.PathReady`.
The explicit arguments of `Ram.LanguageCompiler.PathReady` are
`program w limit depth stmt entry cursor`. All rules below live in
`PathReady`. Use `apply PathReady.at_exec e success` on actual
`ArenaReady e w limit depth cursor cursor` to leave one PathReady goal.
Here `success` proves `control.Satisfies (fun _ => True) (fun _ _ => True) finish`.

In subgoal order, writing P for the same parameters at the indicated statement
and state, and evaluating atoms and primitives in the current locals:

* `skip` closes. `ret` asks for ValueFits of the returned atom.
* `assign` asks for PrimFits. `seq_assign` asks for PrimFits then P at
  `entry.set target (value.eval entry.locals)`.
* `letPrim` asks for PrimFits then P at `entry.cons (value.eval entry.locals)`.
* `ite` asks for `test = true → P yes entry` then `test = false → P no entry`.
* `read` asks for ValueFits of the buffer then
  `∀ z, entry.heap.read b i = .ok z → ValueFits w (kind.toValue z) ∧ P next (entry.cons (kind.toValue z))`.
* `write` asks for ValueFits of the buffer then ValueFits of the stored atom.
  `seq_write` adds `∀ heap, entry.heap.write b i (kind.ofValue v) = .ok heap → P next ⟨entry.locals, heap⟩`.

Successful access and buffer fit supply the index word check internally.
No rule assumes successful termination or supplies a price.

The public `Complexity.Language.Heap.read_index_lt_length loaded` derives
`i < xs.length` directly from `heap.read xs i = .ok v` for any cell type.
Use it inside the read continuation for subsequent arithmetic.

## Implementation and checks

The semantic layer covers the heap, evidence reuse and word checks in
the round's 25/25/20/15/10/5 reference priorities. Traversal, range
transfer and independent clients remain separate work.

Previously `ArenaReady.read_then` exposed a final state, execution and
success premise inside the callback. Both access steps required explicit
index fit. The path rules abstract these witnesses, reuse the read and
assignment steps and derive both index bounds. The standalone write rule
uses `Heap.write_eq_ok_iff`. The sequence reuses that rule on its normal
head and passes the actual store equation forward. No private adapters.

Checked the module directly with locked WSL Lean `-j2` in the designated
scratch. An initial elaboration failure in `seqNormal` was resolved by
identifying the actual tail explicitly. All eleven public theorem axiom
checks reported only `propext` and `Quot.sound`. Locked stdin probes
checked elimination on a write followed by skip and a generic read with a
supplied payload bound. In a write followed by a read, Lean rejected
`exact old z loaded` under `fail_if_success` and accepted
`exact fresh h written z loaded` with the post-write range premise.
The negative probe produced an unused-variable warning for the old fact.

The author still supplies successful execution, primitive and value
ranges and any necessary frame or alias evidence. Only the index word
check follows from successful access plus descriptor fit. Calls, loops
and cursor changes need separate evidence. A useful next check is to
compose a proved frame across the store to recover a disjoint read range.

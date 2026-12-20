# R52 call rules for paired work and depth

## Existing interfaces and gap

A search of the Lean sources and review of `CostBound`, `DepthBound`
and `WorkDepth` found both single-resource rules for a value-binding
call. The discarded-result sequence already had `StmtCostBound.call_seq`
and its uniform specialization. Depth had general sequencing with a
postcondition, but no corresponding uniform rule for that sequence.
The paired structures provided projections and monotonicity, with no
equivalent postcondition-aware call constructors.

## Proof design

Use `StmtDepthBound.seq_of_post` with a middle state consisting of the
original locals and an existentially witnessed output heap. The returned
value witnesses the callee postcondition even though the empty continuation
discards its binding. Invert the normal call and skip evidence to identify
that state. `FunctionTotal.postcondition` supplies the relation for this
very execution. No equality of input and output heaps is needed.

The head uses `StmtDepthBound.call_of_spec` with a zero-depth skip. The
next statement reuses the capacity, giving the maximum of the callee
bound plus one and the next bound. The existing sequence rule preserves
word width, finish and control. There is no new execution relation.

Each joint rule projects the supplied callee and continuation proofs
to the two existing resource interfaces. The program, function index,
arguments and entry are shared by construction. Only the discarded
sequence adds two dispatch instructions to the existing call cost.
The resource and source inputs are distinct proof obligations.

## Author obligations

Supply both contracts, both inputs, and a continuation proof for every
actual value and heap satisfying the postcondition. The two continuation
prices are fixed outside those binders. A price depending on a fresh result
still needs a uniform upper bound or separate state-dependent reasoning.
Neither rule supplies missing separation, proves termination from a price,
nor chooses a resource contract. Driver integration and consumer rejection
tests belong to the other R52 work.

## Validation

The first Lean check failed at `simpa only [Nat.max_zero]` because the
inferred execution implication had metavariables for width, depth, finish
and control instead of the expected universally quantified parameters.
Applying `StmtDepthBound.mono` to the whole head proof and using `max_le`
for the zero-depth continuation kept those parameters intact.

In isolated WSL scratch, with the shared pinned `LEAN_PATH`,
`LEAN_NUM_THREADS=1` and the first exclusive build lock, the corrected
`lean -j2 WorkDepthCalls.lean` exited 0. Scratch-only `#print axioms`
checks for `StmtDepthBound.call_seq_uniform`,
`StmtWorkDepth.call_seq_uniform` and `StmtWorkDepth.call_of_spec` in
`Ram.LanguageCompiler` each reported `[propext, Classical.choice, Quot.sound]`.
No build of the shared checkout was run.

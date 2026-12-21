# R114. Transporting representation facts at a program point

This is a design for review. Names inside the sketches are provisional.
Keep the existing execution relations, the compiler, and the old proof entry points.

## What is missing

A function can return a correct value and a frame for its writes. Its
caller still has to decide which facts about the *input* heap are usable
on the returned heap. That decision is repeated for every wrapper around
a read. Decomposing an entire representation at each call also loses
precisely the abstraction that a function contract should preserve.

The library already has most of the ingredients.

| Existing evidence | What it establishes | Boundary |
| --- | --- | --- |
| [Heap.PreservesOutside](../../../Complexity/Language/Heap/Frame.lean) | Shape extension and exact reads off an absolute write set | A proposition can depend on more than one read |
| [Buffer.CellUpdate](../../../Complexity/Language/Heap/CellUpdate.lean) | Before, after and one allowed cell, also for a no-op | A postcondition may not reveal whether the store ran |
| [Heap.Change](../../../Complexity/Language/Heap/Change.lean) | Representation at the result, conserved observation and frame | A second independent observation needs its own transport law |
| [Array.WriteEffect](../../../Complexity/Data/Array/WriteEffect.lean) | Pointwise mathematical updates with alias order | No heap execution or physical separation |
| [SourcePath](../../../Complexity/Language/Tactic/Effects.lean) | Consume a reached operation and continue on its resulting heap | Opaque application predicates need a law visible at that boundary |

## 1. State a read dependency once

Take a proposition with its model fixed, for example `fun h => rep h t`.
The suggested primitive is a theorem property. It carries neither an
execution nor a second copy of the model.

```lean
abbrev Cells := Set (Nat × Nat)
def SupportedOn (R : Cells) (P : Heap → Prop) : Prop :=
  ∀ {h f : Heap} {W : Cells}, P h →
    Heap.PreservesOutside W h f → Disjoint R W → P f
```

Support is a sufficient, possibly conservative, set of **absolute** read
locations. The index includes object identity and the offset into its
backing object. The proof is directional. Existing object validity can
survive extension, while exact heap size or the absence of a fresh object
generally cannot. Pure facts have empty support. A successful read uses a
singleton. A complete view uses its valid interval and the existing
`PreservesOutside.contents` rule. An empty interval still needs the view
validity proof. A model-dependent index set is frozen at the pre-state.
An existential witness with a varying set needs either a common superset
or elimination to a particular witness before transport.

Combine independent observations by union for conjunction, indexed union
for universal quantification, and weakening to a superset. Avoid a global
typeclass whose output is a supposedly unique footprint. A caller can
choose a coarser or a more precise proof. There is no general rule for
negation or implication from two forward transports.

## 2. Handle overlap by changing the model

For an effect `e : PreservesOutside W h f`, a request for `rep f t` can
use `rep h t` only after a support proof and separation. Otherwise expose
the affected fields. Apply an actual update law such as
`CellUpdate.contents_after` or an algorithmic reconstruction theorem for
the changed projection. Retain disjoint siblings by the same support law.
Recombine only after proving the mathematical relation between the
projections. A conserved traversal order need not conserve a node address.

A write in a subview can overlap a read at a different local index.
An offset equality and the relevant bounds decide a hit. Two updates to
the same physical cell compose in execution order. Use the second value,
even when both handles survive unchanged. A conditional no-op may use
heap equality when known. One cannot recover the selected branch or its
charge from endpoint equality.

## 3. Generate obligations at the reached statement

Use the statement and the continuation in the existing source WP as
the program counter. Reuse the existing generated branch and call equations.
Do not generate another interpreter, a call tree supplied by the author,
or proof goals for all syntactic paths up front.

| Reached operation | Existing inputs | Facts for the continuation | Residual obligation |
| --- | --- | --- | --- |
| Read | Bound and current observation | Value equation on the current heap | Show range or establish the observation |
| Write | Current writable view and index | Actual next heap, update, singleton frame | Re-establish fields that overlap |
| Branch | Guard value or an unresolved comparison | Selected path or separate hypotheses | Prove the branch-specific postcondition |
| Call | Contract at actual arguments and heap | Result, postcondition, frame, returned heap | Callee domain and any recursive decrease |
| Loop back edge | Invariant at the reached state | Next invariant at the actual successor | Invariant step and progress |
| Return | Value and heap | Terminal postcondition | No continuation or unused child IH |

On a request at heap `h₂`, first use an exact local fact. Next try an
explicit postcondition from the incoming edge. Only then transport an
earlier observation, composing frames through the common `h₁` with
`trans_union`. Stop at an unknown edge. Defer unions until a consumer
requires a range, and cache by local proof context, proposition and heap
identity. Distinct branches may supply different existential intermediate
heaps. A join can retain only a proven common postcondition.

The same fact lookup can serve a cost proof for that reached execution.
It supplies no work, depth or word-width theorem. A measured call still
requires compiler readiness and counted steps. Sequential calls add work
and reuse stack by maximum. A skipped continuation pays no callee charge
but still pays its actual branch overhead. No cost bound is a premise for
the total source proof. An inductive theorem on successful calls alone
does not establish totality.

## 4. Integration and falsification

Start with proof rules over existing frames and a public contract for a
wrapped representation. Then plug the rules into the existing observation
lookup used by the WP. Avoid a new top-level tactic. Debug output should
show the requested predicate, latest available heap, incoming operation,
and the first unproved separation or changed-field obligation. Ambiguous
aliases remain visible, without unbounded search or trying to guess a law.

Test two unrelated client shapes, including a composite predicate with
overlapping views and a recursive structure whose writable region changes.
Record the facts which actually vanish from callers, including private
adapters and the cost proof. Require negative controls for an overlapping
slice, a missing range, a stale child heap, a dropped write, a reclaimed
view, an assumption of an executed right branch after a left return, a
missing decrease, and a lost call charge. Handle allocation and scope
exit only via existing lifetime rules which establish the frame on live
objects. If the dominant failures precede heap reasoning, address that
earlier public boundary first.

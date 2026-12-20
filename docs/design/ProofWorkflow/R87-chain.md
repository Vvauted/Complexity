# R87 • Pointwise source evidence in a mutable descent

## Initial investigation before r87-selection

I tested the split of SegmentBeats on its original `visitInput`, the full
measured `layer` and the source path in private WSL slot 2. No public Lean
edits. The new `FunctionTotal.of_eval_at` in
`Complexity.Language.Eval.Pointwise` has the same contract as the example's
`exactCall` used in these trials. Ordinary
application already infers the table, index, arguments, two heaps and result
from each generated function equation here. There is no need to reconstruct
generated names, run the function, or add helper-specific totality wrappers.
If raw equations are accepted, normalize them to the same point contract
before candidate selection or application. Keep ordinary contracts available.

`FunctionTotal.iff_eval` already supplies the logical conversion for a
whole domain. The example's `exactCall` in `Machine.Source` uses it on
`args = actual ∧ heap = entry` with postcondition
`value = result ∧ finish = final`. This proof requires success at that
entry only. Neither an unchanged heap nor a disjoint frame follows in general.

## Ordered and local budgets

I retained all parameters of `splitBudget`, including both entry reads,
the split decision, bounds and both conditional child prices. In order, the
source terms supplied were

```lean
exactCall (route_eval lo hi ql qr cap x a h)
exactCall pushL.eval
exactCall pushR.eval
exactCall left.eval
exactCall right.eval
exactCall join.eval
```

Route preserves `h`. The pushes at `p+p` and `p+p+1` go from `h` to
`h₁` and then to `h₂`. The two visits use `h₂ → h₃ → h₄`. Pull takes
the actual child results `ls` and `rs` at `h₄` and returns `ls+rs` at `f`.

Ordered `function_budget%` paired these with the route property, the
lower property twice, `ihL`, `ihR` and the pull property. With `+local`
I supplied the three helper properties once and the six exact terms.
The solver reused the lower property and found both local recursive bounds.
A single `rfl` checked both pairs of work and depth projections against
`splitBudget` on those same inputs.

* Replacing just the first push term with raw `pushL.eval` failed locally
  with “expected a determined FunctionWorkDepth or FunctionTotal proof”.
  Ordered application rejected its type.
* Giving a genuine route success at `h₁` instead of `h` failed locally
  with “could not establish this part of the selected call input” at
  `h = h₁`. The first push's effect cannot be discarded.
* Replaying the first push for the second in ordered mode left the input
  equality comparing the environment at `p+p+1` with the one at `p+p`
  and the wrong heap, followed by downstream obligations.

## Arena

The full layer passed with its original declaration-local limit. I kept
the guard split and used the same route term, then for example

```lean
arena_call using lowerPrice.property, (exactCall pushL.eval) given pushL
arena_call using lowerPrice.property, (exactCall pushR.eval) given pushR
arena_call using first, (exactCall left.eval)
```

The cut used `update`, the right visit used `second`, and the join used
`pullPrice.property` with `given join`. The selected witness still matters
to specialize the measured side. Width, room, indexing, midpoint arithmetic,
read evidence and both child realizations stayed in place. The inferred
price was definitionally equal by `rfl` to `(layer lhs rhs).val` for
arbitrary child prices.

## Source path and integration boundary

The first source scratch proof failed while deriving a guard with `omega`
and then reported “source_path expects a TotalWP goal”. With explicit
substitution of the input coordinates and no auxiliary guard steps,
`source_path +reads calls` consumed the route contract. After `simp [act]`
the residual was `TotalWP Beats.program (Stmt.call 1 …)` at the first
lower call with heap `h`. This does not establish that the entire source
path closes. The diagnostic submitted before the gate notice subsequently
reported an unsolved body WP in the auxiliary guard step and “source_path
expects a TotalWP goal”. This was a separate scratch attempt with the old
driver. The migration below makes no claim about that path.

I see no blocker to accepting explicit successes in `ram_source_calls +local`
and `source_path +local`. Apply `FunctionTotal.of_eval_at` to the listed
proof in its own table before transporting the resulting contract. Require
determined coordinates and successful evaluation. Keep ordinary local
contract discovery, reject unresolved or failed evaluations, and avoid
scanning arbitrary local equations. The existing reached-input test must
still separate successive calls to the same index. Preserve ambiguity
when multiple distinct contracts match.

In the independent alternating traversal the second call needs contents
for the other view on the first output heap, and the third needs the first
view on the second output heap. The existing frame proof supplies these
through disjointness. An exact success can describe an already identified
transition but cannot establish that frame. Keep general relational
contracts for that use.

## Checks

Private pinned WSL, slot 2 under the exclusive lock, one Lean process
at a time. The paired declarations, price equality, measured layer and
layer equality each reported only `propext`, `Classical.choice` and
`Quot.sound` under `#print axioms`. The source attempt and intentional
rejections are excluded from that audit. The generic public theorem was
inspected by signature. The trials used the existing example theorem.
No launch, compiler constants or execution assumptions changed.

## Migration on r87-selection

In `Machine.Source` the existing `exactCall` now applies
`FunctionTotal.of_eval_at eq` with the direct `Complexity.Language.Eval.Pointwise`
import. All binders and four wrapper clients stayed intact. In
`Machine.VisitBudget` only the explicit selection list in `splitBudget`
changed. The three helper properties are still supplied once. The six
source entries are now the route equation at `h`, both push evaluations,
both child evaluations and the join evaluation. There is no private
conversion or extra witness for this list. The local `ihL` and `ihR`,
the branch evidence, reads and all intermediate heaps remain necessary
inputs to the construction or part of its original domain.

I checked the two Windows files as private copies against the pinned imports
under the slot 2 lock. An initial attempt to prepend a partial scratch
module tree hid the public `Machine.Trace` object. I removed that path
override and checked Source independently. VisitBudget used the published
legacy wrapper signatures. Both files passed, including the existing ordered
proof, rejection of swapped resources, a missing push and an insufficient
postcondition, local ambiguity checks and the numerical checks.
`Visit.paired` and its R86 proof were untouched.

In scratch, I retained the original definition under a fresh name and
proved equality of the work and depth pair by `rfl` on the same parameters.
Reversing the six explicit success equations also passed. Two separate
negative declarations used successful route evaluations with exactly one
change each. Using `h₁` left `h = h₁`. Swapping the bounds left
`Env.cons lo (Env.cons hi rest) = Env.cons hi (Env.cons lo rest)` with the
same remaining arguments. Both were rejected at the selected input.

`#print axioms` for `exactCall`, the route, lower, pull and chmin total
wrappers, `splitBudget`, `Visit.paired`, the price equality and the
reversed selection reported only `propext`, `Classical.choice` and
`Quot.sound`. No shared build or changes to the ordered and measured
routes were needed.

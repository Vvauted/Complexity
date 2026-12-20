# R88 · Reuse a cell contract after a conditional write

## Consumer

Use `Offer.Ops.relay` from [Offer](../../../Examples/Language/Offer.lean)
and the scalar family `lower_at (a : Nat)` from
[OfferCells](../../../Examples/Language/OfferCells.lean). The program calls
`lower xs i v`, passes the returned old value to `lower ys j old` and
returns the second result. Neither helper needs an array model.
The first call may write or leave the cell unchanged.

## First check

Use the existing same-cell application in `OfferCompiled.alias_execute`.
For `xs : Buffer .nat`, `i v a : Nat`, `h : Heap` and
`read : h.read xs i = .ok a`, use the exact function target
`FunctionWorkDepth Ops.program Ops.relayId
(fun args heap => args = Ops.relay_args xs xs i i v ∧ heap = h)
(fun _ _ => relayBudget.price.val) (fun _ _ => relayBudget.nesting.val)`
under that read hypothesis. Open the exact entry and try
`ram_source_calls +local using [lower_at, lowerBudget.property]`.
Compare against the ordered specializations `lower_at a` and
`lower_at (min a v)`. Check the source return `min a v` and final read
against `relay_cells a a` on the same entry. Keep both calls, the compiled
price, one shared internal level and the original launch requirements.

The first post supplies `old = a`, `middle.read xs i = .ok (min a v)`
and a singleton frame. The second offer is `old`. The second scalar
model is `min a v`. Only the reached read justifies this specialization.
The formula can be written in advance here. The heap `middle` cannot.
To exercise a genuinely continuation-local parameter, separately test
one explicit consequence of `lower_at` indexed by `before : Heap` and
`x : Nat`. Its domain is `heap = before ∧ heap.read xs i = .ok x`.
Keep the identical post with the frame starting at `before`. The same
family must select `(h, a)` then `(middle, min a v)`. Record that
consequence as author work if used. The work theorem is already uniform.
There is no reason to manufacture a scalar dependence in its price.

## Guards and scope

* Withhold the entry read. A matching handle and uniform budget cannot
  supply totality. On a strict decrease, try the stale `lower_at a` alone
  at the second call. Require rejection even though its price is identical.
* For different views the real `relay_cells a b` handoff is
  `frame.read_after_cell changed right`. It selects `min a v` or `b`
  by equality of object and absolute offset. A missing right read or
  unknown alias cannot justify blindly reusing `b`. Check the full
  two-read domain separately. Report a missing frame derivation apart
  from family matching. Do not assume disjointness or supply a future heap.
* `relayBudget.property` already bounds every realized call. Keep it as
  the independent reference and out of the selection context. Check the
  source result as well, since constant work cannot detect a stale value.

Inspection only. No Lean runs or proof changes in this phase.

## Private r87-selection checks

At `⟨Ops.relay_args xs xs i i v, h⟩`, assume only
`h.read xs i = .ok a`. The ordered source and paired commands both
passed. So did `source_path +local calls [lower_at a, lower_at (min a v)]`
and `ram_source_calls +local using [lower_at a, lower_at (min a v),
lowerBudget.property]`. In both proofs the actual return and the final
read are `min a v`. The last read needs just
`Nat.min_eq_left (min_le_left a v)` to simplify the second minimum.
For `charge := callCost Ops.program Ops.lowerId lowerBudget.price.val`
the statement uses `charge + (charge + 4)` and depth one. Adding two
for initialization is definitionally `relayBudget.price.val`.

The private `lowerFrom (before : Heap) (x : Nat)` consequence checked.
Its input adds `h = before` to the read of `x`. Its post keeps the
return, updated read and singleton frame from `before`. The proof
projects the second input conjunct and substitutes the first into the
old post. The second specialization depends on the actual returned
heap. This is an extra contract for probing inference, unnecessary for
the existing same-cell proof.

In the staged source proof, stop after `lowerFrom h a`, introduce
`middle` and reject `lowerFrom h (min a v)`. The invocation accepts
`lowerFrom middle (min a v)`. Under a strict decrease both paths also
reject reusing only `lower_at a` or supplying the updated value plus one.
The successful return and final read are then exactly `v`.

### Arbitrary views

Keeping both initial reads and no separation, set `seen` to the conditional
in `cellResult`. Both ordered paths with `lower_at a` and `lower_at seen`
need `middle.read ys j = .ok seen`. Plain `heap_frame` did not close it.
Both r87 local selectors reported `no source domain could be proved for
Ops.lowerId` at the handoff. The new read of the left cell and the
singleton frame were present on the actual intermediate heap.

The existing `frame.read_after_cell changed right` proves this conditional
read directly, including different descriptors naming the same cell. It
also closes the ordered resource premise. The final reversed read follows
from `last.read_after_cell stored changed`. Use `ite_eq_right_iff.mpr`
to reduce its equality to the alias implication. Under that equality
`seen = min a v` and `min (min a v) a = min a v`. This proves the complete
`cellResult`, including `frame.trans_union last`, without splitting the
execution. The library lemma handles the alias split internally.
Guards rejected unconditional old-right and changed-left answers,
changing the queried index to `j+1`, and dropping the original right read.

Private slot 2 used the exclusive lock with `LEAN_NUM_THREADS=1` and
`lean -j2 Relay.lean`. Scratch `#print axioms` on `ordered`, `selected`,
`lowerFrom`, `staged`, `general` and `expired` gave only `propext`,
`Classical.choice` and `Quot.sound`.

## r88-selection

[CallFamilies](../../ComplexityDocs/Verification/CallFamilies.lean)
uses the original program and scalar family. Both
`source_path +local calls [lower_at]` and
`ram_source_calls +local using [lowerBudget.property, lower_at]` close
the same-cell chain with the ordinary final minimum simplification and
reflexive budget comparisons. There is no explicit second model.
The second proof repeats both paths with `lowerFrom`. They infer the
actual returned heap and the new payload before the second offer.
The private consequence is the only extra contract. No heap is supplied
to either invocation of the tactic.

Unguarded strict-decrease controls with only `lower_at a` failed on
`finalHeap✝.read xs i = Except.ok a` and `heap✝.read xs i = Except.ok a`.
Pinning both specializations to the initial heap instead produced
`no source domain could be proved for Ops.lowerId` in both paths.
No heartbeat failure was involved. The chapter also checks the existing
function work and depth by reflexivity. The private copy passed in slot 2
under the same settings. Scratch `#print axioms` on `sameCell`,
`lowerFrom` and `decrease` reported only `propext`, `Classical.choice`
and `Quot.sound`.

The arbitrary-view probe still stops on r88-selection. With both initial
reads and only the family, the first unresolved input is
`finalHeap✝.read ys j = Except.ok b` on the source path and
`heap✝.read ys j = Except.ok b` on the paired path. The selected payload
is the original right value. The address comparison is unknown, so this
candidate fails validation. General coverage would need to derive the
conditional read from the frame, current read and prior read before
selecting the payload. The guide confines its claim to the same cell.

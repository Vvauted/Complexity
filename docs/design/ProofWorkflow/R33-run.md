# R33 trace interface

Windows definitions available for integration. Direct compilation passed.
Under `Ram.LanguageCompiler`, use `plan : ArenaSeries program Model Request`
with fields `slot r`, `args m r`, `expected m r`, `next m r`.
Use `plan.finish m rs` (foldl), `plan.Legal allowed m rs` (recursive conjunction),
`plan.Eval m heap rs finalHeap`, `plan.Call m r current` with fields
`depth launch outcome returned` and projection `call.next`.
Use `plan.Run m current rs final steps accesses frames`,
`.nil m current`, `.cons call rest`. The cons indices are
`call.outcome.result.steps + steps`, `call.outcome.heapAccesses ∪ accesses`,
`max (call.depth + 1) frames`. Implicit naturals are `w limit`.
Checked theorems include `Run.source`, `Run.append` and `finish_append`.

## Scope and proof effort

The planning reference allocates 25% to array and heap framing, 25% to evidence
reuse, 20% to calls, 15% to control flow, 10% to resource bounds and 5% to
diagnostics and docs. This part concentrates on reuse and call composition
because a changing arena needs a common transition before either bound can apply.

Previously a client outside fixed placement or the initializer/reply protocol
would need its own history, memory projection, source induction and bookkeeping
for joining step sums, access unions and frame maxima. Here `Call.next` delegates
to `Session.State.ofExecution`. `Run.source` uses each outcome's evaluation
and return equality. `Run.append` needs a suffix at `plan.finish m xs` and the
exact returned state. Its proof reassociates the three indices once in the
library. There is no private adapter.

The author supplies the typed schedule, local launch (including width,
capacity and rootedness), matching execution and result. Model correspondence,
alias conditions and admissibility belong to client invariants. `Legal` is
independent of `Run`. Erasure supplies no converse cost inference. Preloading
does not implement argument preparation, state-word forwarding or driver I/O.
Admitted frames are an envelope, not measured live storage. A useful independent
check is to join batches whose slots have different arities after allocation.

## Verification

Sandbox WSL access failed with `E_ACCESSDENIED`. The authorized retry used
the private r33-run cache, shared second lock, one Lean process at a time,
`LEAN_NUM_THREADS=1` and `lean -j2`. Direct compilation of the complete
module produced its exact olean. Importing it and checking `@Run.cons` and
`@Eval.cons` confirmed the indices above. `#print axioms` reported
`propext`, `Classical.choice` and `Quot.sound` for both run theorems,
and only `propext` and `Quot.sound` for `finish_append`. This check covers
the abstract trace module only. The induction, footprint and concrete program
checks are separate assignments.

The following stdin probe passed under the same lock. Direct application
rejects unrelated boundary states even with heap equality in context, and
rejects arena representation alone in the launch field. The positive controls
explicitly align the states and provide the launch.

```lean
import Complexity.Computability.Ram.Compiler.Language.Arena.Series
open Complexity.Language Ram.LanguageCompiler
variable {sig : List Signature} {p : Complexity.Language.Program sig}
variable {M R : Type} {plan : ArenaSeries p M R} {w limit : Nat}
variable {m : M} {x y z other : Session.State w limit} {xs ys : List R}
variable {s t f g : Nat} {a b : Finset (Ram.Word w)}
example (left : plan.Run m x xs y s a f)
    (right : plan.Run (plan.finish m xs) other ys z t b g)
    (_heap : y.heap = other.heap) (boundary : y = other) :
    plan.Run m x (xs ++ ys) z (s+t) (a ∪ b) (max f g) := by
  fail_if_success exact left.append right
  subst other
  exact left.append right
example (r : R) (d : Nat)
    (out : FunctionArenaExecution p (plan.slot r) d limit x.placement
      (plan.args m r) x.heap x.entry)
    (ok : out.value = plan.expected m r)
    (launch : FunctionArenaLaunch p (plan.slot r) d limit x.placement
      (plan.args m r) x.heap x.cursor x.entry) : plan.Call m r x := by
  fail_if_success exact ⟨d, x.arena, out, ok⟩
  exact ⟨d, launch, out, ok⟩
```

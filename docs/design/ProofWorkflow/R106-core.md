# R106 Induction from a successful source invocation

## Interface in `Complexity.Language.Verification.CallInduction`

```lean
namespace Complexity.Language
variable {signatures : List Signature}

def Along (program : Program signatures)
    (P : ∀ fn : Fin signatures.length,
      Env signatures[fn].params → Heap → Value signatures[fn].result → Heap → Prop)
    {Γ : List Ty} {result : Ty} (stmt : Stmt signatures Γ result) (entry : State Γ) : Prop

def atSlot (fn : Fin signatures.length)
    (motive : Env signatures[fn].params → Heap → Value signatures[fn].result → Heap → Prop)
    (other : Fin signatures.length) (args : Env signatures[other].params) (heap : Heap)
    (v : Value signatures[other].result) (f : Heap) : Prop

theorem Exec.along {program : Program signatures} {Γ : List Ty} {result : Ty}
    {stmt : Stmt signatures Γ result} {entry finish : State Γ} {control : Control result}
    (execution : Exec program stmt entry finish control)
    {P : ∀ fn : Fin signatures.length,
      Env signatures[fn].params → Heap → Value signatures[fn].result → Heap → Prop}
    (step : ∀ fn args heap v f, program.eval fn args heap = Part.some (.ok v, f) →
      Along program P (program.body fn) ⟨args, heap⟩ → P fn args heap v f) :
    Along program P stmt entry

theorem Program.induct_eval_at (program : Program signatures) (fn : Fin signatures.length)
    (motive : Env signatures[fn].params → Heap → Value signatures[fn].result → Heap → Prop)
    (step : ∀ args heap v f, program.eval fn args heap = Part.some (.ok v, f) →
      Along program (atSlot fn motive) (program.body fn) ⟨args, heap⟩ → motive args heap v f) :
    ∀ args heap v f, program.eval fn args heap = Part.some (.ok v, f) → motive args heap v f

end Complexity.Language
```

`atSlot fn motive other args heap v f` accepts an equality
`other = fn`. At the selected slot apply the hypothesis to `rfl`.
A reached call reduces to a function of the returned value, its final
heap and the exact successful equation. It yields the slot predicate and
the continuation evidence. A sequence uses the actual normal execution
of the first statement. The loop case is opaque and gives only `True`.

## Proof architecture

Only `Complexity.Language.Eval.Basic` is imported. The structural
definition follows continuations without unfolding a called body.
`Exec.along` uses one induction on an existing `Exec` proof with arbitrary
finish and control. Its step is closed over every table slot. At a
successful call, `Program.eval_eq_ok_iff` supplies a returned execution.
`Exec.deterministic` identifies its finish and control with the actual
callee's. Apply the step to the callee hypothesis and retain the separate
continuation hypothesis on the restored caller locals and returned heap.
The same comparison excludes a returned equation when the actual callee
faulted or fell through.

The normal sequence case identifies the intermediate state by
determinism. An early return or fault excludes a normal successor.
Read, node and slice continuations require the observed successful
payload. Allocation and node construction use the existing heap
operations. Both scope rules retain the body hypothesis. The loop
boundary offers no hypothesis about a guard, iteration or call in a loop.

`Program.induct_eval_at` opens the given successful equation once.
It uses the all-slot theorem with `atSlot fn motive`. Substituting
`other = fn` reduces the two transports and lets the supplied step
apply. No recursion measure, resource premise, second semantics or
algorithm-specific adapter is involved. A client must still establish
its step and the successful equations for calls it uses. This theorem
does not imply termination on arbitrary inputs or a cost bound.

## Private checks

The first proof draft parsed a comma after `nomatch` as another
discriminant. Lean reported too few fields for `And.intro` in the
false and some branches. Parenthesizing the two expressions resolved
the issue without changing any statement.

The checked Windows source matched the private file before its appended
tests. In WSL slot 2, `lean -j2` under the exclusive lock with
`LEAN_NUM_THREADS=1` and the pinned public imports checked both theorem
heads and the following applications under the original limits.

* Two consecutive calls to the same abstract slot yielded both motives
  by applying the corresponding field to `rfl`. The second call used
  the first value in its locals and the first call's final heap.
* A successful store advanced the sequence with
  `path.2 _ (.write written)`. A returned head retained its own
  hypotheses and precluded a normal continuation.
* Unguarded checks gave application type mismatches for exchanging a
  result, exchanging an outgoing heap, using the original heap for the
  second call, using `.returned v` where `.normal` was required, and
  passing `rfl` for an undetermined equality `other = fn`. None failed
  on a resource limit.

`#print axioms` on `Exec.along`, `Program.induct_eval_at` and the three
private positive proofs reported only `propext`, `Classical.choice` and
`Quot.sound`.

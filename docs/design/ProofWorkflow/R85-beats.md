# R85 conditional paired bounds for a range update

## Public inputs

`Visit.measured` needs four descriptor lengths below `2^w`, the strict
bound for 2, `B ≤ 2^w` and strict bounds for `p, lo, hi, ql, qr, cap`.
It is polymorphic in the arena limit and cursor. Its `Run` uses
`Beats.chminBody` on the original `Beats.chmin_args` and heap, returns
at the same cursor and charges `toll * n` with internal capacity `d + 1`.
The source witness is the original `Visit`, including the actual pushes,
recursive visits and join in the split case.

The target is the existing `visitBound` with work `toll * n + 2` and
depth `d + 1`. `FunctionWorkDepth.of_stmt` adds the return-flag
initialization exactly once. The two equalities in `visitInput` identify
the argument environment and heap for the entire domain. No invocation
charge, halt, representation, width or arena hypothesis belongs in
this conditional interface.

## Initial private witness and projection

Private scratch imported the pinned `Machine.VisitBudget`. The first
unconditional theorem proved

```lean
∃ w, ∀ limit cursor, Run t w limit cursor (d+1) p lo hi ql qr cap h (toll * n)
```

from `run : Visit t B ql qr cap p lo hi h s f n d` alone. In particular
the current measured theorem requires no choice of a represented arena.
For one instance I chose the largest unsigned word as the limit and 1
as both cursors. The strict bound on 2 leaves room for that cursor.
These instantiate a quantifier over all limits and cursors. They do not
claim the preloaded heap is physically represented at those settings.

While the library theorem is pending, `project` is an explicit proof
parameter quantified over arbitrary signatures, programs, statements,
entries, widths, limits, depths, cursors and bounds. Its only premise
is `ArenaReturns prog w limit depth stmt entry cursor last bound` and
its conclusion is `StmtWorkDepth prog stmt entry bound depth`. It is
not a postulate or a specialized Beats bound. The projection result
therefore remains conditional on this general theorem. The witness
proof itself has no such parameter.

Both a use of the existential witness and this direct proof checked
at the unchanged target of `Visit.paired`.

```lean
apply FunctionWorkDepth.of_stmt
rintro args heap ⟨argsEq, heapEq⟩
subst args heap
let w := t.mx.length + t.snd.length + t.cnt.length + t.sm.length +
  2 + B + p + lo + hi + ql + qr + cap
have wide : w < 2^w := Nat.lt_two_pow_self
refine project (w := w) (limit := 2^w - 1) (cursor := 1) (last := 1) ?_
apply run.measured
· constructor <;> omega
all_goals omega
```

The finite sum is the only program-specific range bookkeeping. It
mentions every input bound once. Ordinary arithmetic proves the entire
`Fits` record and remaining inequalities. No extra induction, case
adapter, traversal or width theorem is needed. There is little evidence
here for a specialized finite-witness API. The independent six-call
split budget and its refusal checks can stay in place when migrating
the full induction.

## Diagnostics and validation

* At an unrelated heap `k` the required entry contained `heap := k`,
  while the supplied run began at `h`. Changing the root to `p+1`
  similarly required the different `Beats.chmin_args` environment.
* A requested depth of `d` disagreed with the actual `d+1` run.
  At a given width, omitting the cap bound from the measured proof
  left exactly `⊢ cap < 2 ^ w`.
* Comparing `toll * n` directly with its predecessor hit the default
  recursion limit. That failure is excluded. Generalizing the same
  `toll * n` in both the goal and measured witness gave a clean
  application type mismatch between the supplied `Run … work`
  and required `ArenaReturns … (work - 1)`. This checks the projection
  input and does not assert optimality of the step allowance.

With the exclusive WSL slot 2 lock, `LEAN_NUM_THREADS=1`, `lean -j2`
and unchanged limits, `#print axioms` on `Visit.finiteMeasurement`,
`Visit.projected` and `Visit.projectedInline` reported only `propext`,
`Classical.choice` and `Quot.sound`. The last two take the explicit
bridge parameter described above. The inline check preceded the
deliberate work mismatch in the diagnostic file. The standalone
witness and first projected proof compiled cleanly. No public Lean file
changed during this initial probe.

## Public r85-rule migration

`Machine.VisitBudget` now imports `Arena.Measured.WorkDepth`. The
published `Visit.paired` applies `FunctionWorkDepth.of_stmt`, substitutes
the exact input, constructs the width inline and applies the checked
`ArenaReturns.workDepth` to `run.measured` as above. The projection
parameter and the existential helper exist only in the earlier scratch
probe. There is no duplicate induction. The full `splitBudget` and
all ordered and local checks were preserved verbatim. Neither the
measured proof nor the actual launch, word and capacity obligations
of `Visit.executeAt` changed.

The Windows file was copied to isolated WSL scratch and passed the
pinned Lean check without warnings under the same lock and settings.
`#check Visit.paired` confirmed the original `Visit` premise and
`visitBound t p lo hi ql qr cap h (toll * n + 2) (d + 1)` result.
`#print axioms` on `Visit.paired`, `ArenaReturns.workDepth`,
`splitBudget` and `pullBudget` each reported only `propext`,
`Classical.choice` and `Quot.sound`.

A separate diagnostic file applied the public theorem directly to a
`Run t w limit cursor (d + 1) p lo hi ql qr cap h work` witness.
Lean reported four application type mismatches at the measured argument
when the requested target used heap `k`, index `p + 1`, depth `d`
or work `work - 1`, respectively. Supplying the other range proofs to
`run.measured` at an arbitrary width left exactly `⊢ cap < 2 ^ w`.
All five diagnostics were observed without timeouts or option changes.

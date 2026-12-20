# R73. Directional source WP rules

## Dispatcher interface

Import `Complexity.Language.Verification.PathRules`. All names below
are fully qualified. All parameters except the listed proof premises
are implicit. The reached goal fixes the program, local context, result,
entry and postconditions. At an access specify the actual witness by
name to keep the effect equation first.

| Statement | Rule | Explicit premises in order |
| --- | --- | --- |
| True branch | `Complexity.Language.TotalWP.ite_true` | `test : condition.eval entry.locals = true`, then `body` for `yes` |
| False branch | `Complexity.Language.TotalWP.ite_false` | `test : condition.eval entry.locals = false`, then `body` for `no` |
| Read | `Complexity.Language.TotalWP.read (kind := kind) (value := value)` | `loaded`, then `body` at `State.cons (kind.toValue value) entry` |
| Write | `Complexity.Language.TotalWP.write (kind := kind) (heap := heap)` | `written`, then `post : normal ⟨entry.locals, heap⟩` |
| Primitive binding | `Complexity.Language.TotalWP.letPrim` | `body` at `State.cons (value.eval entry.locals) entry` |
| Sequence | `Complexity.Language.TotalWP.seq_step` | `head : TotalWP program first (TotalWP program second normal returned) returned entry` |
| Assignment | `Complexity.Language.TotalWP.assign` | `post : normal (entry.set target (value.eval entry.locals))` |
| Return | `Complexity.Language.TotalWP.ret` | `post : returned (value.eval entry.locals) entry` |
| Skip | `Complexity.Language.TotalWP.skip` | `post : normal entry` |

The read, write, primitive and assignment rules already exist in
`Complexity.Language.Verification`. Its `TotalWP.seq` asks the author for
an intermediate predicate and a second proof. Use `seq_step` for the
single-premise form. The normal path enters the second statement at
the actual intermediate state. A return bypasses it.

## Implementation and author obligations

The new module imports only `Complexity.Language.Verification`.
`ite_true` and `ite_false` select the corresponding side of `ite_iff`.
The latter takes equality to `false` directly. `seq_step`, `ret` and
`skip` are the backward directions of the existing equivalences.
There is no program argument fixed to the suffix automaton and no
restriction on result, local context or cell type. The existing
`TotalWP.write` applies to a single store. After `seq_step`, its normal
postcondition is already the required continuation on the resulting heap.
No combined store-and-tail rule or private adapter is needed.

The caller must prove the current Boolean decision, actual access
equations and final postconditions. Read and primitive bindings remove
their scoped local on either exit. The write equation uses
`kind.ofValue (value.eval entry.locals)` and the read continuation uses
`kind.toValue value`. A transported observation still needs a proof
at the reached heap. No loop decrease, source access or separation
premise follows from a cost assumption.

## Isolated acceptance

Scratch controls applied the rules directly to polymorphic goals.
The first path wrote a cell, read at the returned heap, and returned
the bound value together with a postcondition identifying that heap.
A different payload and a missing write failed at the first premise.
A read on the original heap and a read at an unrelated index both
failed at the second access. Supplying the actual equations succeeded.
Another path returned on a true test before a store without requiring
any proof of that store. Removing the guard prevented direct closure.
The false branch checked normal completion through skip. A final path
assigned a local, bound a primitive and returned the new scoped value
while retaining the updated outer locals.

The complete module and scratch controls passed without Lean warnings
in the private WSL directory under the exclusive slot 2 lock with
the pinned public path, `LEAN_NUM_THREADS=1` and `lean -j2`.
Scratch `#print axioms` for every rule in the table reported only
`propext` and `Quot.sound`. No compilation failures occurred. These
checks cover the theorem interface. The dispatcher and consumer
integration remain with their respective authors.

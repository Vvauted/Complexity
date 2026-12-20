# R75 deterministic work and depth steps

## Integration contract

Import `Complexity.Computability.Ram.Compiler.Language.WorkDepthSteps`.
All six theorems are in `Ram.LanguageCompiler.StmtWorkDepth`.
Program, syntax, entry, continuation prices `work` and `bound` and
operation outputs are implicit. All conclusions retain depth `bound`.
Each `body` below is a single paired continuation at those prices.
There is no execution or realization argument.

| Theorem | Explicit premises in order | Continuation entry | Conclusion work |
| --- | --- | --- | --- |
| `letPrim` | `body` | `State.cons (value.eval entry.locals) entry` | `primCodeSize value + work` |
| `ite_true` | `test`, `body` for yes | `entry` | `work + 3` |
| `ite_false` | `test`, `body` for no | `entry` | `work + 2` |
| `read` | `loaded`, `body` | `State.cons (kind.toValue value) entry` | `readCodeSize + work` |
| `seq_assign` | `body` | `entry.set target (value.eval entry.locals)` | `primCodeSize value + 2 + work` |
| `seq_write` | `written`, `body` | `⟨entry.locals, heap⟩` | `writeCodeSize + 2 + work` |

The test is `condition.eval entry.locals = true` or `= false`.
The read takes implicit `{value : CellValue kind}` and requires
`entry.heap.read (buffer.eval entry.locals) (index.eval entry.locals) = .ok value`.
The store takes implicit `{heap : Heap}` and requires
`entry.heap.write (buffer.eval entry.locals) (index.eval entry.locals)
(kind.ofValue (value.eval entry.locals)) = .ok heap`.
Both sequence rules use `second` for the suffix.

The general cost rule `seq_of_post` asks for an early-return allowance
even when the head cannot return. Its extra unit cannot be justified for
zero suffix work. The private shared lemma `seq_normal` inverts the cost
execution and uses determinism against the normal head execution to
exclude early return and identify the intermediate state. Assignment and
successful write supply that execution internally. The depth proof uses
`StmtDepthBound.seq_of_post` with `max 0 bound ≤ bound`. The read rules
for cost and depth both use uniqueness of the successful read result.

## Validation

The unchanged module passed standalone WSL Lean in isolated slot 1 with
the pinned public path, exclusive lock, `LEAN_NUM_THREADS=1` and `lean -j2`.
Scratch examples verified that plain `apply` on both read and write accepts
the equality first, infers its output and then accepts the matching body.
`fail_if_success` confirmed that a write followed by a proof at the original
entry fails when the returned heap is independently quantified.
`#print axioms` reported only `propext`, `Classical.choice` and `Quot.sound`
for all six public rules and the private sequence lemma.

Authors still supply the selected guard or successful operation on the
actual entry and prove the continuation at its resulting state. These
conditional resource rules do not establish termination or machine safety.

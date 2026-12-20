# R87 private controls on r87-selection

## Actual entries

The generated writer stores `v` at `xs[i]` on heap `h` and returns `i`.
The caller passes that result to a reader. From `h.write xs i v = .ok f`,
the scratch proofs used the generated equations and `Heap.read_write` to
establish the writer success ending at `f` and the reader success on `f`.
The caller returns `v` with final heap `f`. No equality of `h` and `f`
was given. The ordinary `source_path +access` writer proof also passed.

The public source and resource selectors accepted the reversed equation
order. The actual source and paired call steps were

```lean
source_path +access +local calls [readsuccess, writesuccess]
ram_source_calls +local using [writer.property, reader.property, readsuccess,
  writesuccess, writesuccess, readsuccess]
```

Both also finished with duplicated writer and reader equations. With
both an old-heap reader equation and the actual reader equation in the
list they selected the latter. The ordered source and budget proofs used
`FunctionTotal.of_eval_at` on each success in call order. The inferred
`function_budget% ... +local` work and depth agreed with the ordered
budget by reflexivity. The interactive paired controls checked against
those same prices. Resource proofs remained necessary on the paired path.

## Refusals

Each row was tried on both paths. A scratch-only diagnostic wrapper
restored the goal on rejection, printed the actual exception and failed
on unexpected acceptance. I checked the messages individually. Each
proof then closed using the appropriate evidence.

| Explicit selection | Observed refusal |
| --- | --- |
| Reader success at the initial heap only | The second input required `f = h`. |
| Writer equation for another program over the same signatures | No source contract for `Cells.putId` in `Cells.program`. |
| Reader at index `j` on the correct heap | Equality of arguments containing `i` and `j` was unproved. |
| Writer alone with the correct reader equation in local context | No source contract for `Cells.readBackId`. |
| Additional finite fault equation | Expected determined contract or successful evaluation proof. |
| Additional equation with abstract result | Same rejection during collection. |
| Success theorem with its store premise left as a hole | Same rejection during collection, despite the available store fact. |
| Exact writer plus its proved weakening retaining only heap information | Multiple applicable source contracts for `Cells.putId`. Each selector recommended its ordered form. |

The last four controls included the correct equations too. The ambiguity
test used `FunctionTotal.consequence` with the same domain, so both
postconditions were justified. A correct call could not excuse a malformed
explicit candidate. No selector issue was found.

## Validation

Both isolated WSL runs exited successfully under slot 1 with the pinned
public path, exclusive lock, `LEAN_NUM_THREADS=1` and `lean -j2`. No timeout
or option change occurred. The diagnostic wrapper produced unused-tactic
warnings because each refusal intentionally restored the proof state.
The standalone positive check was clean. Scratch `#print axioms` gave
`propext` and `Quot.sound` for the plain writer access proof. The ordered
and local source callers, their budgets and the four grouped control
proofs used only `propext`, `Classical.choice` and `Quot.sound`.
No public Lean source was edited.

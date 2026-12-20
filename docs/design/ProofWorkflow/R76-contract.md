# R76 source call contracts

## Decision

Reuse `Complexity.Language.TotalWP.call` from `Complexity.Language.Verification`.
For a goal headed by `TotalWP program (.call fn args k) normal returned entry`,
give `g.apply` the partially applied term `TotalWP.call callee`, where
`callee : FunctionTotal program fn pre post`. Ordinary Lean `apply` produced
these two goals in order, including on generated source bodies.

```lean
pre (args.eval entry.locals) entry.heap

∀ value finalHeap, post (args.eval entry.locals) entry.heap value finalHeap →
  TotalWP program k (fun finish => normal finish.tail)
    (fun result finish => returned result finish.tail)
    (State.cons value ⟨entry.locals, finalHeap⟩)
```

Keep the input goal if it needs author evidence. Introduce fresh binders on
the second goal. Both exits drop the result local and keep the reached heap.
Discarding a result still requires reasoning at that heap. No additional
logical direction, source file, tactic or resource premise is needed.

## Existing composition

`FunctionTotal.of_wp` opens a function body with normal fallthrough forbidden.
`FunctionTotal.wp` recovers the body WP on a supplied input.
`FunctionTotal.consequence` changes the domain and result relation with proofs.
`FunctionTotal.postcondition` uses determinism when an execution is already
available. None requires a caller to reprove a callee body at a call.

For `Stmt.callOfEq`, `Complexity.Language.Linking.Verification` provides
`TotalWP.callOfEq same callee` with the same two obligations at the transported
signature. `FunctionTotal.renameCalls embedding spec` supplies the corresponding
contract at the mapped function using the embedding's signature equality.
`Language/Range/Fold.lean` supplies the input and resumes an assignment.
`Language/Buffer/Map.lean` uses the returned frame to recover observations
before writing. These uses and the linking direction were inspected in source.

## Isolated checks

WSL slot 1 used the exclusive lock, pinned public path, `LEAN_NUM_THREADS=1`
and `lean -j2 Contract.lean`. Only `Complexity.Language.Syntax` and
`Complexity.Language.Linking.Verification` were imported. The frontend
required separate parameter binders and reported a missing `source_program`
elaborator with `Syntax.Core` alone. The public syntax import resolved it.

Scratch proved a writer's totality from successful store existence, returning
the index and the precise store equality. A reader required a read equality
and returned its value with unchanged heap. The caller applied both contracts
directly. Substituting the returned index and using `Heap.read_write written`
established the second input. The final postcondition retained the store
equality and read value. No heap identity for the writer was assumed.

Lean rejected applying the reader at the writer call and a contract for a
different program with the same signature table. Removing the input defeated
`assumption`. Without the index equality the write fact alone did not match
the dependent read. A proposed read on the initial heap failed to discharge
the reached-heap goal. A return followed by an arbitrary suffix closed via
`seq_iff` and `ret_iff` without any suffix contract. Applying the call rule at
the return failed. The negative probes produced two lint warnings for the
unreachable step after stale evidence and a variable used only in a rejected
application. The check exited successfully.

`#print axioms` reported `propext` and `Quot.sound` for both call rules and
the early return. The generated caller also used `Classical.choice`.
The remaining work for a path driver is contract selection, input discharge
and exposing the postcondition. Actual frame, arithmetic and invariant facts
still have to follow from the supplied evidence.

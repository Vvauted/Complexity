# R108 Reached iterations and safe scope exits

## Design

Use the existing `Exec` recursor and determinism. A loop head is reachable
from the entry by zero or more pairs of a true guard and a normally
completed body. Both executions share the guard's actual output state.
At each such head, retain `Along` for the guard. Require a true guard
execution before giving `Along` for the body. This includes the last
guard and any returning body, with no step after an early return.

Keep the loop as one dynamic boundary for code generation. Project the
successful execution, reached call hypotheses and corresponding postcondition
together. For scopes, reuse `TotalWP.scope_iff` and distinguish the safety
proof on the full body state from the continuation on the retained prefix
of its final heap. Both rules take only the path as an explicit argument.

## Checks

Check the generic statements and their dependencies, guard and body calls
at a later head, and both exit modes. A false guard cannot admit its body,
a returning body cannot advance a round, and a scope cannot discard an
escaping root. The rules consume finite evidence and supply no termination
argument, width guarantee or cost bound.

## Proof interface

In the loop handlers, `loopRun` is an `Exec` proof and `reached` has
type `Along pg P (.while guard body) entry`. For a proof
`reach : Relation.ReflTransGen (LoopStep pg guard body) entry current`,
`(reached current reach).1` supplies the guard hypotheses.
`(reached current reach).2 afterGuard test` supplies the body hypotheses
when `test` proves the guard returned true at that state. The first head
uses `.refl`. Extend a prefix by `reach.tail ⟨_, test, normal⟩` with a
normal body execution. The call case of `Along` still requires a success
equation at the actual arguments and heap.

`PathEvidence.scope` returns a path through the body. Each successful
exit wraps two propositions in `ScopeExit`. Its `.safe` projection is a
`ScopeSafe` proof and `.next` continues with the retained heap. A return
passes its payload directly to the return postcondition.

## Private checks

The WSL stdin probe combined the local call induction, path evidence and
control rules over their direct dependencies. The syntax import already
included the two earlier modules, so the separate syntax compatibility
probe used the control rules alone. Both passed. Further checked examples
used self-call hypotheses in the guard and body at arbitrary reachable heads.
Determinism refuted a step with a false guard or returning body. A faulting
body or an escaping normal exit contradicted the successful scope path.
`Exec.along`, `Program.induct_eval_at`, `PathEvidence.loop` and
`PathEvidence.scope` reported only `propext`, `Classical.choice` and
`Quot.sound`. Neither projection required an axiom.

## Generated induction in the public example

[ControlInduction.lean](../../../Examples/Language/ControlInduction.lean)
declares two functions inline and uses ordinary `induction success using`
with their generated theorems. No lookup aliases or manual induction rules
are needed. The WSL stdin check used the full file with its own imports.
Both generated theorems and both application proofs passed with only the
same three standard axioms. The smaller `Syntax.Core` import alone did
not install the elaborator for this declaration. The example uses
`Syntax` and `Syntax.Induction`.

* `choose_of_success` uses the safety fact in both generated handlers to
  recover rootedness of a borrowed buffer that is never read. The read of
  the fresh cell occurs only in the early return handler. Initialization
  and prefix restriction prove the result and exact input heap on exit.
  The proof needs neither an assumed root nor a hand-written scope rule.
* `depth_of_success` uses the two loop outcomes and the self-call
  hypothesis from the true guard's body. The final return of zero is
  available only on normal exit. Each positive call returns from the first
  iteration, so this application exercises nested invocations but no
  second round of the same invocation. The generic reachability check
  above covers arbitrary normal prefixes.

The generator supplies the outer split, actual execution and reached
hypotheses. Inside the loop the author still inverts `Exec`, pairs guard
and body observations with `Along`, follows the primitive bindings, and
rules out a normal completion of the returning body. No private traversal
or duplicate execution semantics is used. A reusable way to expose a
reached iteration as a path would reduce that remaining work. Neither
example proves existence of a successful invocation.

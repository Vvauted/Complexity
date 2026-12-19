# R27 · Transfer a read range

Compiler interface in `Arena/ReadFacts.lean`

```lean
Ram.LanguageCompiler.ReadFacts.derive? (loaded : Lean.Expr) :
    Lean.Meta.MetaM (Option Lean.Expr)
```

The caller supplies evidence of `h.read xs i = .ok v` for a natural
word. Return evidence of `v < B` from either a local universal read
contract or a matching contents observation and pointwise array bound.
Keep the actual heap, view, index and result. A miss returns `none`.
No tactic registration, width selection, frame inference or budget.

Transfer owns proof construction and isolated checks. The coordinator
owns traversal and arithmetic. The reference split is 25/25/20/15/10/5.
This component emphasizes heap evidence and its reuse in safety checks.
Check successful specialization, stale heap, wrong view and missing
data with independent Lean probes before integration.

## Implementation and verification

The two private lemmas transport the pointwise bound through
`Buffer.Contents.getElem_of_read` or specialize the universal callback.
The helper checks the complete premise by definitional equality, comparing
heap and view before comparing read contracts. It tries contracts first,
then observations paired with array bounds in local order. It isolates
metavariable state and rejects unresolved inputs and outputs.

Previously an author selected the observation, recovered an index and
element equality, substituted and applied the array bound, or explicitly
applied a callback. This step now needs only the successful read proof
when the local premises are present. No client adapter was added.
Authors still establish those premises at the reached heap, including
any frame across a write, and relate the resulting bound to word width.
This component proves no execution, termination, cost or separation fact.

Pinned WSL Lean checked the module and the following independent stdin
probes in the assigned private cache, serialized with the shared lock
(`lean -j2`, `LEAN_NUM_THREADS=1`). Four positive proofs and twelve
rejection checks passed. An initial scratch probe used an unavailable
`FVarId.toExpr` projection. The corrected probe below uses local declarations.
The final state-only check draws an unused-tactic warning because it
intentionally leaves the goal unchanged. Integration belongs to the
coordinator. No aggregate build was run.

The supported shapes expose the read equation, contents and strict
inequality directly. The bound may be any local natural expression
independent of the quantified variables. Only one proof is returned.
A future goal-directed consumer could select among several bounds
or request an index-dependent contract after specializing the index.

### Scratch reproduction

The local probe elaborator below exists only in the stdin check.

```lean
import Complexity.Computability.Ram.Compiler.Language.Arena.ReadFacts
open Lean Elab Tactic Meta
open Complexity.Language Ram.LanguageCompiler.ReadFacts
elab "probe" x:ident : tactic => withMainContext do
  let loaded ← getFVarId x
  let result ← derive? (mkFVar loaded)
  if (← getMainTarget).isConstOf ``True then
    if result.isSome then throwError "unexpected evidence"
    closeMainGoalUsing `probe fun _ _ => pure (mkConst ``True.intro)
  else
    let some p := result | throwError "missing evidence"
    if p.hasMVar then throwError "metavariable"
    closeMainGoalUsing `probe fun _ _ => pure p

set_option linter.unusedVariables false
variable (h old : Heap) (xs ys : Buffer .nat) (i v n : Nat) (a b : Array Nat)
example (obs : xs.Contents h a) (small : ∀ j (hj : j < a.size), a[j] < n*n+1) (r : h.read xs i = .ok v) : v < n*n+1 := by probe r
example (small : ∀ {j x : Nat}, h.read xs j = .ok x → x < n*n+1) (r : h.read xs i = .ok v) : v < n*n+1 := by probe r
example (obs : xs.Contents old a) (small : ∀ j (hj : j < a.size), a[j] < n) (r : h.read xs i = .ok v) : True := by probe r
example (obs : ys.Contents h a) (small : ∀ j (hj : j < a.size), a[j] < n) (r : h.read xs i = .ok v) : True := by probe r
example (obs : xs.Contents h a) (r : h.read xs i = .ok v) : True := by probe r
example (small : ∀ {j x : Nat}, old.read xs j = .ok x → x < n) (r : h.read xs i = .ok v) : True := by probe r
example (small : ∀ {j x : Nat}, h.read ys j = .ok x → x < n) (r : h.read xs i = .ok v) : True := by probe r
example (obs : xs.Contents h a) (small : ∀ j (hj : j < b.size), b[j] < n) (r : h.read xs i = .ok v) : True := by probe r
example (small : ∀ {j x : Nat}, h.read xs j = .ok x → j < n) (r : h.read xs i = .ok v) : True := by probe r
example  (r : h.read xs i = .ok v) : True := by probe r
example (small : ∀ j x : Nat, h.read xs j = .ok x → x < 2^n)
    (r : h.read xs (i+1) = .ok (v+1)) : v+1 < 2^n := by probe r
example (other : ∀ {j x : Nat}, h.read ys j = .ok x → x < n)
    (small : ∀ j (hj : j < a.size), a[j] < n)
    (obs : xs.Contents h a) (r : h.read xs i = .ok v) : v < n := by probe r
example (zs : Buffer .bool) (r : h.read zs i = .ok true) : True := by probe r
example (r : i = v) : True := by probe r
example (small : ∀ {j x : Nat}, h.read xs j = .ok x → x < j+1)
    (r : h.read xs i = .ok v) : True := by probe r
example (small : ∀ {j x : Nat}, h.read xs j = .ok x → x < n)
    (r : h.read xs i = .ok v) : True := by
  run_tac
    let x ← mkFreshExprMVar (mkConst ``Nat)
    let t ← inferType ((← getLCtx).findFromUserName? `r).get!.toExpr
    let p ← mkFreshExprMVar (t.replaceFVar ((← getLCtx).findFromUserName? `v).get!.toExpr x)
    if (← derive? p).isSome || (← x.mvarId!.isAssigned) then throwError "leak"
  trivial
```

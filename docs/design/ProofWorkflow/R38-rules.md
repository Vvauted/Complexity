# R38 paired statement and function bounds

Import `Complexity.Computability.Ram.Compiler.Language.WorkDepth` and open
`Ram.LanguageCompiler`. Use the ordinary constructor `⟨costProof, depthProof⟩`
to reuse two existing contracts. The projections `.cost` and `.depth`
recover those contract types directly.

| Rule | Evidence the author supplies |
| --- | --- |
| `StmtWorkDepth.mk` | `StmtCostBound` and `StmtDepthBound` for the same program, statement and entry |
| `StmtWorkDepth.mono` | One `StmtWorkDepth` at local bounds, then the work inequality and the depth inequality |
| `FunctionWorkDepth.mk` | `FunctionCostBound` and `FunctionDepthBound` for the same program, function and precondition |
| `FunctionWorkDepth.of_stmt` | A paired body proof for every argument environment and heap satisfying the precondition |
| `FunctionWorkDepth.mono_bound` | One paired function proof, then pointwise work and depth comparisons on that same domain |

The body rule takes `∀ args heap, pre args heap → StmtWorkDepth program
(program.body fn) ⟨args, heap⟩ (work args heap) (bound args heap)`. It produces
`FunctionWorkDepth program fn pre (fun args heap => work args heap + 2) bound`.
The existing function rules charge the two return-flag initialization instructions
once and preserve internal depth. The outer invocation frame remains separate.

A recursive author can induct once and pass the resulting pair to both existing
rules. Both structural traversals still need their own resource arguments.
The pair does not infer a branch, pick a precondition or assign a cost from
the depth. Both projections require a realized execution. Establishing source
termination, realization, value ranges, machine capacity and heap space remains
separate. Rebuilding the same outcome at sufficient depth preserves word width,
final state and control. The pair makes no claim of exact or minimal usage.

## Engineering log

The first check used `signatures[fn].params` in the function structure and
chained field notation on statement proofs. Lean reported the following
diagnostics verbatim.

```text
Complexity/Computability/Ram/Compiler/Language/WorkDepth.lean:26:0: error: (kernel) declaration has metavariables 'Ram.LanguageCompiler.FunctionWorkDepth'
Complexity/Computability/Ram/Compiler/Language/WorkDepth.lean:40:10: error(lean.invalidField): Invalid field `mono`: The environment does not contain `Function.mono`, so it is not possible to project the field `mono` from an expression
  h.cost
of type
  ∀ (execution : RealizedExec program ?m.27 ?m.28 stmt entry ?m.29 ?m.30) {steps : ℕ},
    ExecutionCost execution steps → steps ≤ work
Complexity/Computability/Ram/Compiler/Language/WorkDepth.lean:40:31: error(lean.invalidField): Invalid field `mono`: The environment does not contain `Function.mono`, so it is not possible to project the field `mono` from an expression
  h.depth
of type
  RealizedExec program ?m.39 ?m.40 stmt entry ?m.41 ?m.42 → RealizedExec program ?m.39 bound stmt entry ?m.41 ?m.42
Complexity/Computability/Ram/Compiler/Language/WorkDepth.lean:48:17: warning: unused variable `body`

Note: This linter can be disabled with `set_option linter.unusedVariables false`
Complexity/Computability/Ram/Compiler/Language/WorkDepth.lean:55:20: warning: unused variable `h`

Note: This linter can be disabled with `set_option linter.unusedVariables false`
Complexity/Computability/Ram/Compiler/Language/WorkDepth.lean:56:5: warning: unused variable `budget`

Note: This linter can be disabled with `set_option linter.unusedVariables false`
Complexity/Computability/Ram/Compiler/Language/WorkDepth.lean:57:5: warning: unused variable `capacity`

Note: This linter can be disabled with `set_option linter.unusedVariables false`
```

Fully qualifying the two statement weakening rules fixed both field errors.
Moving the signature parameter onto the structure and separating the two
price binders left the kernel failure at line 25. Using
`Env (signatures.get fn).params` for the dependent structure parameters
resolved it while retaining the original projections. The rules still accept
the ordinary `signatures[fn].params` notation by definitional equality.
The direct module check then passed in the private WSL scratch with
`lean -j2` under the shared lock.

A separate proof over arbitrary entries checked the goal order after
`apply StmtWorkDepth.mono`. The first three goals are

```text
⊢ StmtWorkDepth program stmt entry ?work ?bound
⊢ ?work ≤ w'
⊢ ?bound ≤ d'
```

Lean also lists the two pending `Nat` values. Supplying
`exact ⟨hw, hd⟩` in the first goal instantiates both, leaving just the
inequalities. The same check applied `FunctionWorkDepth.of_stmt` to a
function goal with the wrapper and built a function pair from existing
contracts before weakening both bounds. No private conversion lemma was
needed. A separate `#print axioms` check on both constructors, four projections
and three rules reported only `propext`, `Classical.choice` and `Quot.sound`.

The first negative probe used the keyword `omit` as a local proof name,
so its failure did not establish rejection of a missing wrapper. Its first
diagnostics are preserved below.

```text
<stdin>:13:5: warning: unused variable `ho`

Note: This linter can be disabled with `set_option linter.unusedVariables false`
<stdin>:21:5: warning: unused variable `ho`

Note: This linter can be disabled with `set_option linter.unusedVariables false`
<stdin>:37:9: error: unexpected token 'omit'; expected '(', ':=', '|' or term
<stdin>:35:72: error: unsolved goals
signatures : List Signature
program : Program signatures
Γ : List Ty
result : Ty
stmt : Stmt signatures Γ result
entry : State Γ
w d w' d' : ℕ
fn : Fin signatures.length
pre : Env signatures[fn].params → Heap → Prop
work bound work' bound' : Env signatures[fn].params → Heap → ℕ
step :
  ∀ (a : Env signatures[fn].params) (h : Heap),
    pre a h → StmtWorkDepth program (program.body fn) { locals := a, heap := h } (work a h) (bound a h)
⊢ FunctionWorkDepth program fn pre (fun a h => work a h + 2) bound
<stdin>:37:13: error: unexpected token ':'; expected '[' or identifier
```

Renaming that local proof to `missingWrapper` and marking the negative-only
hypotheses with a leading underscore gave a clean check. With independent
symbolic inputs, `fail_if_success` verified rejection of mismatched statement
entries, distinct function preconditions, using either comparison for both
resources and dropping the wrapper. Each check closed the positive version
of its goal as well.

For bounds that do not expose a final `+ 2`, use `mono_bound` with a
pointwise comparison. If these comparisons require authors to repeat their
argument setup, a paired analogue of the existing `of_pointwise` rules is a
candidate for a future round.

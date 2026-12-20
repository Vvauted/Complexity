# R47 independent review of induction handlers

## Decision and scope

Share the proof of the split and descent. Keep the predicate arbitrary.
One client can quantify over new heaps and arguments in its motive while
another can require additional representation hypotheses there. A fact
outside the motive becomes a requirement for both clients. Check that
boundary in the inferred theorem type. Neither a branch name nor a final
result proves a guard, a frame, a resource charge or a termination fact.

This review concerns the proof reuse and contract portions of the
25/25/20/15/10/5 plan. It checks Lean primitives and independent proof
obligations in isolation. No library edits, driver, application adapters,
historical measurements or shared builds.

## Proposed acceptance checks

1. Prefer an existing functional induction theorem when its recursive
   hypotheses and guard equations already suffice. Otherwise introduce a
   rigid local predicate or a protected motive whose identity and lack of
   assignment are checked after running tactics. Require the instantiated
   leaf to be that exact predicate applied to one well-typed index.
   Unification with a fresh assignable predicate is too permissive.
2. Run tactics under `Elab.Term.withoutErrToSorry`. Inspect errors even
   when tactic execution returns normally. The printed `Elab.Tactic.run`
   catches aborts and restores the outer pending list in a finalizer.
   Synthesize pending obligations inside its action with
   `Elab.Term.synthesizeSyntheticMVarsNoPostponing`. Reject unfinished
   side goals, even if a tactic removed them from the visible list.
3. Capture the branch label before reverting. Require unique usable
   names. Identify locals by ID against the outer context, in declaration
   order. Preserve dependencies including let values, instances, guard
   proofs and specialized induction hypotheses. Never abstract arbitrary
   outer assumptions as new branch facts. Reject unsupported dependencies
   between handlers. A proof hole in an index or local type also matters.
4. Instantiate the root after reverting. Abstract only the motive and
   approved handlers, in dependency order. Inspect both final proof and
   inferred type for expression and universe metavariables, loose bound
   variables, escaping locals and `hasSorry`. Close any allowed outer
   parameters at declaration time. Require ordinary kernel acceptance and
   audit transitive axioms. Direct syntax scans cannot check dependencies
   hidden behind constants.

## Pinned API results

WSL inherited the Windows Complexity directory. Scratch was confined to
`~/complexity-loop-night/agents/r47-review`. Each file imports only
`Lean`. Checks use the pinned Lake environment's `LEAN_PATH`,
`LEAN_NUM_THREADS=1` and `flock "$HOME/.complexity-loop-second.lock" lean -j2`.
`Interfaces.lean` passed. Its `#print axioms Nat.rec` reported no axioms.
The following are the checked signatures with `open Lean Meta` and
implicit universes omitted.

```lean
MVarId.revert (mvarId : MVarId) (fvarIds : Array FVarId)
  (preserveOrder clearAuxDeclsInsteadOfRevert : Bool := false) :
  MetaM (Array FVarId × MVarId)
Elab.Tactic.run (mvarId : MVarId) (x : Elab.Tactic.TacticM Unit) :
  Elab.TermElabM (List MVarId)
Meta.mkLambdaFVars (xs : Array Expr) (e : Expr) (usedOnly : Bool := false)
  (usedLetOnly : Bool := true) (etaReduce : Bool := false)
  (generalizeNondepLet : Bool := true)
  (binderInfoForMVars : BinderInfo := BinderInfo.implicit) : MetaM Expr
Meta.mkFreshExprSyntheticOpaqueMVar (type : Expr)
  (tag : Name := Name.anonymous) : MetaM Expr
Expr.collectMVars (s : CollectMVars.State) (e : Expr) : CollectMVars.State
Meta.getMVars (e : Expr) : MetaM (Array MVarId)
MVarId.getTag (mvarId : MVarId) : MetaM Name
MVarId.withContext {n : Type → Type} [MonadControlT MetaM n] [Monad n]
  {α : Type} (mvarId : MVarId) : n α → n α
Expr.hasSorry (e : Expr) : Bool
Elab.Term.withoutErrToSorry {m : Type → Type} {α : Type}
  [MonadFunctorT Elab.TermElabM m] : m α → m α
LocalContext.getFVarIds (lctx : LocalContext) : Array FVarId
```

`Abstraction.lean` initially queried the nonexistent `Lean.Core.hasErrors`.
After replacing that probe with `Lean.MessageLog.hasErrors`, the check
passed. Reverting `n` from a synthetic opaque `?step : ?motive n` preserved
the tag and user name. Instantiation produced `fun n => ?step n`.
`mkLambdaFVars #[p, mkMVar h] body (binderInfoForMVars := .default)`
abstracted both metavariables and passed `Meta.check` with no remaining
metavariables. The default would make those binders implicit. The printed
`revert` includes forward dependencies and treats auxiliary declarations
specially. The printout of `abstractMVars` shows general abstraction with
no handler whitelist. `mkAuxTheorem` takes an existing type and value.
I found no built-in in these probes that selects and names just the
approved tactic goals as theorem premises.

`Controls.lean` passed. An ordinary hand-written split eliminator and its
`induction … using` consumer (`splitStep`, `allStates`) both reported no
axioms. Opposite guard proofs and use of a predecessor IH at the successor
failed under `fail_if_success`. In a separate meta check the index used
`False.elim` on an unassigned proof. `getMVars` on the leaf returned one
hole, its type returned two, and abstraction of just the predicate and
leaf correctly left `hasMVar` true. This was a diagnostic expression only.
No such declaration was added.

## First published driver

The remaining files imported only `Complexity.Tactic.BranchInduction`
from the shared pinned path. The first publication failed the positive
control. Minimal reproduction from `Delay.lean:29:14` follows.

```lean
def single := branch_induction (i : Nat) =>
  branch_case leaf
```

Lean reported `unresolved proof obligation in branch analysis` at
`∀ (i : Nat), _branchInduction.motive i`. A separate meta experiment
showed why. After `intro` and `revert`, `getMVars root` found an anonymous
delayed assignment followed by the actual leaf. `getMVarsNoDelayed`
found just the leaf. Direct abstraction still produced
`fun leaf i => ?m.2`. Within `withoutModifyingState`, temporarily assigning
the leaf to a fresh local of the generalized type, instantiating the root
and abstracting the predicate and local produced
`fun motive leaf i => leaf i`. The expression passed `Meta.check` and
had no free variables or metavariables. The assignment was rolled back.
This is an isolated mechanism check, not a driver implementation.

- `Branches.lean:9:24` failed at the negative guard of the Nat induction
  with an outer threshold. Line 45 hit the same error before diagnosing
  duplicate labels. Line 51 rejected a purported `n < n` branch with
  `expected the induction motive at one input`. Line 55 left `False`
  unsolved. A local proof depending on the positive guard failed at line 58.
  The forged tag and shadowed predicate examples also hit unresolved
  obligations, so these failures do not establish robust rejection.
- `Tree.lean:9:15` failed on the odd branch after strong induction,
  successor decomposition, specialization at `Nat.lt_succ_self k` and a
  parity split. Line 39 failed on a dependent `Fin n` split. Neither
  consumer transfer nor handler order was established. Any `sorryAx`
  printed for declarations after Lean error recovery is a failed check.
- `Identity.lean` first rejected a compound theorem binder as non-atomic.
  An ordinary local `let` did allow the same name. Line 12 then reported
  that `fail_if_success` unexpectedly succeeded on the enclosed tactic.

```lean
example (i : Nat) : True := by
  let _branchInduction.motive : Nat → Prop := fun _ => True
  change _branchInduction.motive i
  fail_if_success branch_case unregistered
  trivial
```

This shows a recognition defect. It does not prove kernel unsoundness.
Check the actual predicate ID and the identity of each registered handler.
A user name or a goal tag alone cannot authenticate either. Recheck the
generalized conclusion under its telescope. Check branch order explicitly
since proof traversal need not follow tactic order.

## Transfer assessment

`Functional.lean` passed after replacing an unavailable `Nat.le.trans_eq`
projection by commutativity and `Nat.succ_le_succ`. For a structurally
recursive function with a threshold, Lean generated `descend.induct q`
with base, positive and negative guard premises, each recursive case
already carrying its predecessor IH. `#print axioms` gave none for the
rule and only `propext` for its upper bound proved with ordinary
`induction … using`. No private adapter was needed. Repeating that split
in the driver would add work. The potential benefit is sharing additional
proof decisions absent from an existing rule, such as representation
cases and specialized descent. Require two independent motives and
inspect their actual assumptions before claiming that benefit. No
application correspondence, safety, separation or resource obligation
was discharged by these tests.

`Manual.lean` checked the intended strong-induction type independently
by writing its three handler types and applying each handler by hand.
The same proof tree and `transfer` consumer from `Tree.lean` then passed.
Its IH was applied to a fresh argument. A second consumer `other` used
an arbitrary predicate and rejected both reversed guards. The manual
`descent` rule and `other` used no axioms, `transfer` used only `propext`.
The hand-written telescope and three handler applications are the full
extra adaptation here. No hidden helper was needed. The branch proof
still supplies the decrease. This control isolates the first driver
failure from the mathematical obligations.

## Scoped publication retest

Reused the same scratch files with the updated public import under the
same per-invocation lock. No local copy of the driver or extra helper.

- `Delay.lean` now accepted the single leaf. `Identity.lean` passed its
  outside-scope negative control with an unused-variable warning and no
  axioms for `outside`.
- In the mixed positive and negative `Branches.lean`, the printed proof
  of `routes` had arguments `q motive start below above i`. The successor
  dispatch applied each handler to the predecessor, its IH and the actual
  guard. `routes`, `consume` and `dependentBranch` used no axioms. Copying
  the guard with `have a : i = 0 := h` exported two proofs of the same
  equation. Both came from the split. Avoid redundant locals.
- Expected failures were the shadowing predicate at 32:45, a hidden
  `False` with the old spoofed tag at 37:14, duplicate `repeatName` at
  45:17, and a descent goal masquerading as a case at 51:24. The
  unsolved `False` at 55:20 remained an error. Its secondary diagnostic
  at 54:18 printed a raw free variable. Queries about failed declarations
  also failed. The file intentionally exited nonzero.
- `Tree.lean` passed. Both `descent` and `dependentIndex` used no axioms.
  The latter retained `hk : k < n` in both `Fin n` cases. `transfer`
  used only `propext`. In the zero case the generated rule still passed
  `∀ m, m < 0 → motive m` to the handler. That argument was absent
  from the manual rule. It is discharged internally at the branch,
  with no new obligation on the caller's input.

### Ordering, dependent premises and final controls

`Scoped.lean` rejected a hidden equation after a negative guard even
when the tactic removed its goal from the visible list. Line 76 reported
`unresolved proof obligation in branch analysis` with `_fvar.728 = 0`.
An unmarked branch, a plain `False` case and a shadowing local predicate
also failed. A missing newline in this scratch file joined the last
axiom query to the second consumer declaration. The corrected final
suite separates them. A first attempt to write that suite also stopped
before Lean because a diagnostic contained PowerShell single quotes.
Doubling those literal quotes fixed the scratch invocation.

`Checked.lean` completed successfully with the four expected diagnostics
checked by `#guard_msgs` for duplicate labels, missing descent, a shadow
predicate and a hidden tagged `False`. The outside-scope rejection used
`fail_if_success`. The successful `#print axioms` results were as follows.

| Declarations | Dependencies |
| --- | --- |
| `descent`, `dependentIndex`, `other`, `reorder`, `carry` | none |
| `routes`, `consume`, `outside` | none |
| `transfer` | `propext` |

- One explicit `clear ih` in the zero branch recovered exactly the
  manual three-handler type. Both unchanged consumers accepted it,
  including the one applying its IH at a fresh argument. No helper,
  private imitation of a program or additional input assumption was
  required. Authors still split, specialize and justify descent.
- The Boolean cases were written true first. The explicit type check
  accepted `∀ P : Bool → Prop, P false → P true → ∀ b, P b`.
  The printed names were `off`, then `on`. Use names when consuming
  the proof. This checks constructor order for this tree only.
- `carry` retained a local definition of `j` as `k + 1` in the handler
  and the dependent proof `j = k + 1`. The definition did not turn into
  an arbitrary independent input.

No positive failure remains in this suite. Improving local names in
side-goal diagnostics would help. The reviewed final scan checks
`hasExprMVar`, which alone does not check universe metavariables.
If closure before declaration elaboration is required, inspect levels
after resolving universe parameters as well. The tests cover ordinary
tactic misuse and one forged old tag. They give no security guarantee
against arbitrary metaprograms modifying elaborator state. Reuse the
existing functional rule whenever its cases already fit.

## Checked manual consumer

The later guide assignment added only
`docs/ComplexityDocs/Verification/BranchInduction.lean` and this review
update. Manual registration and the shared build remain with the
coordinator. The guide imports the public tactic alone. No program or
resource contract was copied or changed.

The common proof decision is whether an index is below a positive stride.
In the other branch `Nat.sub_lt` justifies using the result one stride
back. A bound on a periodic function and monotonicity of division use
different predicates. The second applies its IH at `m - d`. Only
positivity is common to the rules. Neither the periodicity hypothesis
nor the comparison enters the other proof. Authors still supply the
period equation or the two division rewrites and subtraction comparison.
There is no private adapter. Prefer an existing `.induct_unfolding` when
the defining equations already provide the relevant decisions. A scratch
API probe found no `Nat.div.induct_unfolding` in this import.

The first check failed because the case patterns put the IH before the
guard. Specializing after the split introduces the new IH after the
guard. Both consumers now use `step i h ih`. Clearing the unused initial
IH avoids an extra premise. The printed final rule takes `d`, positivity,
`motive`, then exactly these two handlers and the index.

```lean
∀ n, n < d → motive n
∀ n, ¬ n < d → motive (n - d) → motive n
```

The complete guide ran in isolated WSL against the updated shared
`LEAN_PATH` with the exclusive lock and exited zero. Both `#guard_msgs`
controls passed for duplicate names and attempted descent at the same
index. Neither diagnostic matches generated local names. A separate
scratch copy named the anonymous division proof solely for
`#print axioms`. The initial `omega` version used `propext` and
`Quot.sound`. After using the direct subtraction lemma the exact guide
and audit both passed again. Final `byStride` used no axioms. Both
`periodicBound` and the division proof used only `propext`. The printed
binder was `motive`. This run did not repeat the old hidden-equation
diagnostic probe.

# R55 imported recursive calls

## Design and boundary

Use a scratch copy of DependentCalls with the public WSL imports. Keep
the existing explicit `scanBounds` for comparison. Fix the two arrays,
key and requested prefix outside a subtype of pairs. Both function
bounds ignore their environment and heap arguments. No launch, width,
execution witness or hand-selected price enters the synthesis proof.
The coordinator owns the driver. This review checks inference, reuse
of the input predicate and rejection of missing postconditions.

## Witness construction

The following proof shape elaborated in the same namespace and variable
context as the original consumer.

```lean
noncomputable def direct :
    {p : Nat × Nat // FunctionWorkDepth Wrapper.program Wrapper.scanId
      (Wrapper.scan_onArgs (ready a b key len)) (fun _ _ => p.1) (fun _ _ => p.2)} :=
  ⟨(_, _), by
    ram_source_bounds_intro (xs ys k n)
    rintro h ⟨hk, hn, left, right, fit, next⟩
    ram_source_calls using
      [(bounds a key len, countTotal a key len),
       (bounds b key (run a key len), countTotal b key (run a key len))]
      via Wrapper.imports.Trailing.embedding
    all_goals exact Nat.le_refl _⟩
```

The direct pair accepts the generated entry charge. A second probe using
`(_ + 2, _)` also worked, so neither an entry pattern nor another helper
was necessary. The author chose the mathematical indices and paired
contracts in order. No environment simplification, parameter substitution
or local slot selection was needed. Plain `intro h facts` with packed
`ready` left the first resource and source domains, followed by the
second resource and source domains. Reflexivity cannot discharge those
conjunctions.

## Minimum input preparation

The unnamed `ram_source_bounds_intro` followed by
`rintro _ ⟨_, _, _, _, _, _⟩` also worked. To avoid counting fields,
use `intro _ facts` followed by `simp only [ready] at facts`. The
resulting conjunction still contains generated projections. There is
no need to name or simplify them. Adding `Wrapper.scan_onArgs` to
the simplification also worked. A useful library improvement would
expose the supplied predicate as a conjunction without that hint.

## Formula checks

The remaining goals were `budget` then `capacity`. The first compared
the nested sum including the return charge against a fresh body-work
variable. The second compared the nested maximum against the depth
projection of the pair with the entry charge already present.
Reflexivity assigned both. No newly introduced input or return value
occurs in the recovered prices.

These checks run after the witness is complete. Neither the formulas
nor `scanBounds` select the witnesses.

```lean
theorem inferredWork : (direct a b key len).val.1 =
    countWork (run a key len) + (countWork (run b key (run a key len)) + 4) + 2 := by
  rfl

theorem inferredDepth : (direct a b key len).val.2 =
    max (run a key len + 1) (max (run b key (run a key len) + 1) 0) := by
  rfl

theorem scanPrices : (direct a b key len).val =
    (countWork (run a key len) + countWork (run b key (run a key len)) + 4 + 2,
     max (run a key len + 1) (run b key (run a key len) + 1)) := by
  apply Prod.ext
  · rw [inferredWork]
    simp [Nat.add_assoc]
  · rw [inferredDepth]
    simp
```

## Controls and validation

In a separate inferred pair, replacing the first postcondition by
heap preservation via `FunctionTotal.consequence` left two obligations
for the second call, resource input then source input. Both required
`k = key ∧ value = run a key len ∧ ys.Contents heap b ∧ value ≤ b.size`.
The final combined probe also checked this rejection with
`fail_if_success`, trying reflexivity and requiring completion before
retrying with the full contract. The only private proof reused from
the consumer is the existing evaluation wrapper `countTotal`.

All probes used serial locked WSL `lean -j2` in isolated r55-import
scratch with the public pinned path. The diagnostic pass displayed the
two price goals with `trace_state`. The final pass without tracing
succeeded without warnings. `#print axioms` on the inferred package,
both raw projection equations and the normalized pair equality reported
only `propext`, `Classical.choice` and `Quot.sound`. This checks prices
fixed by the surrounding mathematical inputs. A continuation whose
price actually depends on an uneliminated fresh result still needs a
uniform bound or a state-dependent rule.

## Public CallBudget migration

The public `scanBudget` uses `FunctionBudgetOn` and the ordered imported
chain directly. The macro exposes the packed `ready` predicate itself.
The author supplies the original domain, two mathematical instances of
the existing contracts and the embedding. No input introduction, formula,
launch, environment transport or new private adapter enters inference.
The existing private `countTotal` still packages `count_eval`.
`scanTotal` is unchanged and independent of the budget. The original
`scanBounds` statement follows from `scanBudget.property` after one
reassociation of the work sum. The depth expression matches by reduction.

The negative probe used `FunctionTotal.consequence` to keep only the
returned heap equality. With `fail_if_success` around `exact function_budget%`,
Lean logged two errors from the nested proof but reported success for
the outer tactic. The retained test uses the manual's `#check_failure`
with only informational output dropped. Plain `#check` in scratch
confirmed exactly two errors on the second domain. The macro attempted
`Nat.le_refl` against the conjunction containing `value = run a key len`,
the current contents and the bound. A diagnostic distinguishing open
input obligations from price comparisons would help here.

The final file importing `Examples.Language.WorkDepth` and
`Complexity.Computability.Ram.Compiler.Language.CallBudget` passed
locked WSL `lean -j2` in isolated scratch using the pinned public path.
A second locked pass with `#print axioms` on `scanBudget`, `scanTotal`,
`scanBounds` and `countTotal` reported only `propext`, `Classical.choice`
and `Quot.sound` for each.

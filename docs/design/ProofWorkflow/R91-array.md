# A uniform price for both runtime caps

## Proposed continuation of R88

Keep `Alternating.adjust`, its imports and the R88 declarations intact.
Only `a b : Array Nat` are external parameters here. The input predicate
and the source postcondition for `adjust_contract` would be

```lean
def views (xs ys : Buffer .nat) (_ _ : Nat) (h : Heap) :=
  xs.Contents h a ∧ ys.Contents h b ∧ xs.Disjoint ys

theorem adjustTotalForViews :
    adjust_contract (views a b)
      (fun xs ys cap q _ out finish =>
        out = ys ∧ xs.Contents finish (updated q (updated cap a)) ∧
          ys.Contents finish (updated q b)) := by
  apply FunctionTotal.of_wp
  intro args heap input
  source_path +local calls [boundedMap_total_frame] via imports.Implementation.embedding
  exact ⟨rfl, by assumption, by buffer_frame⟩
```

Both views can still share an object. The frames must transport the right
input past the first write, the updated left past the second and the right
result past the third. The first cap still determines actual stored values.

## Proposed syntax and comparison

```lean
noncomputable def adjustBudgetForViews :
    FunctionBudgetOn program adjustId (adjust_onArgs (views a b)) :=
  function_budget% program adjustId on (adjust_onArgs (views a b)) +local using
    [boundedMap_total_frame, boundedMap_workDepth]
    via imports.Implementation.embedding simp [Array.size_map]

theorem adjustBoundsForViews :
    FunctionWorkDepth program adjustId (adjust_onArgs (views a b))
      (fun _ _ => price a.size b.size + 2) (fun _ _ => 2) := by
  exact (adjustBudgetForViews a b).property
```

Check the two projected fields against these same numbers by reflexivity
in scratch. The independent body price in `FramedCalls` charges left,
right, left and the buffer return. Initialization still adds 2. Each
callee has depth 1 and sequential calls share depth 2. Neither comparison
should participate in choosing a contract or inferring either field.

R88 exposed the third charge as
`boundedMapBodyBound (Array.map (fun x => min (x + 1) cap) a).size`.
Only the size needs rewriting. Apply the supplied rule to the concrete
charge after specialization and before assigning a witness outside the
cap's scope. The abstract family mentions only `contents.size`. Keep
the specialized contents and all source goals intact.

## Existing route and pending checks

The ordered and local macros in `CallBudget` and `LocalCalls` both end
with `Nat.le_refl` on budget and capacity. Neither accepts rewrite rules.
For this input cap, try the existing interactive form first inside
`⟨_, _, by …⟩` with `ram_source_calls_intro`, then the same
`ram_source_calls +local using` list and embedding. Try
`rw [Array.size_map]` before `exact Nat.le_refl _` in the budget case.
Keep `case capacity => exact Nat.le_refl _`. R88 reached that budget comparison.
This route may suffice here but a return value scoped to an inner
continuation can disappear before that comparison.

Pending coordinator clearance. No Lean run yet. Check the unannotated
failure, a postcondition using an unrelated external cap, missing
separation, omitted initialization and insufficient depth. Inspect the
actual failing obligations and print axioms for the successful declarations.

## Private check of the existing interface

The source proof above passed verbatim with the actual runtime cap.
The interactive alternative already works on this example. The complete
body of `adjustBudgetForViews` was

```lean
  ⟨_, _, by
    ram_source_calls_intro
    ram_source_calls +local using [boundedMap_total_frame, boundedMap_workDepth]
      via imports.Implementation.embedding
    case budget =>
      rw [Array.size_map]
    case capacity => exact Nat.le_refl _⟩
```

The rewrite closes the work comparison by reflexivity. The initially
proposed extra `exact Nat.le_refl _` there produced `No goals to be solved`.
No unfolding of `updated`, arithmetic solver, price hint or local helper
was necessary. Both projections checked by `rfl` against
`price a.size b.size + 2` and `2`. The proposed `adjustBoundsForViews`
passed directly from `.property`. In locked WSL slot 1 using pinned
imports and unchanged settings, `#print axioms` on the corrected total,
budget and paired bound reported only `propext`, `Classical.choice` and
`Quot.sound`. A syntax extension would abbreviate an existing proof here.
This example does not establish that a final rewrite suffices for a
value introduced inside a narrower return continuation.

## Refusal checks

* With an unrelated external `p` in the postcondition, `assumption` failed on
  `Buffer.Contents args.head finalHeap✝ (updated args.tail.tail.tail.head (updated p a))`.
  The observed first cap was `args.tail.tail.head`. Removing disjointness
  separately produced `could not establish the selected source input`.
* The unannotated local budget macro failed at the work comparison with
  the third `boundedMapBodyBound (Array.map (fun x => min (x + 1) arg✝¹) a).size`
  still present. Using the successful certificate at depth 1 gave a type
  mismatch against its depth 2.
* Directly matching `.property` against body work alone hit the default
  heartbeat limit at `whnf`. I discarded this as a refusal check. Instead
  I proved `¬ ((adjustBudgetForViews a b).work ≤ price a.size b.size)`
  by rewriting the projection to the independently checked price plus 2
  by reflexivity, then applying
  `Nat.not_le_of_lt (Nat.lt_add_of_pos_right (by decide))`. This checks
  the inferred witness, without asserting optimality of the bound.
  The additional theorem passed with the same three axioms and unchanged
settings. All Lean changes remained private.

## Published unrestricted contract

With the pinned `CallPrices` and `LocalCalls` modules the proposed
`via imports.Implementation.embedding simp [Array.size_map]` passed.
`views` keeps the two actual observations and separation. Neither
`adjustTotalForViews` nor `adjustBudgetForViews` takes an external cap.
The source proof still checks refusal of the stale left snapshot.
`adjustTotal` now specializes the unrestricted result by
`FunctionTotal.consequence` using the prior input equality. Keeping
`adjustBudget` and its original comparison preserves the prior work
expression on reduction and the example of selection by scalar equality.
`repeated` remains unchanged.

In the private full module both projections again checked by reflexivity.
`adjustBoundsForViews` uses the generated property directly. The three
new declarations and `adjustTotal`, `adjustBudget`, `adjustBounds` and
`repeated` all reported only `propext`, `Classical.choice` and
`Quot.sound` under `#print axioms`. The published Windows source matches
the checked text excluding the private checks.

The new macro also passed the strict initialization comparison above.
The separate unguarded checks reproduced exactly four failures on this
build. The unrelated cap failed at the left contents, omitting the rule
left the cap in the third charge, depth 1 failed at the property and
missing separation blocked the source input. None hit a heartbeat limit.

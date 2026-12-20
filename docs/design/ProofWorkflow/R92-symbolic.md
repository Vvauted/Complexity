# R92 • Symbolic writer charge

Private pinned slot 2 reused the `IntermediateCalls` program and the
`CurrentCalls` proofs through `budget`, renamed `ordered` in scratch.
Keep the same input, heap effects and nesting. Add

```lean
private theorem charge (k : Nat) : FunctionWorkDepth Entries.program Entries.putId
    (fun _ _ => True) (fun _ _ => writer.price.val + k) (fun _ _ => writer.nesting.val) :=
  writer.property.mono_bound (fun _ _ _ => Nat.le_add_right _ _) (fun _ _ _ => Nat.le_refl _)

private def charged (k : Nat) := function_budget% Entries.program Entries.checkCellId on
  (Entries.checkCell_onArgs (ready a))
  using [(charge k, putTotal a), (reader.property, fetchTotal 1)]
```

Try the existing `paired` proof with `charge k` in place of
`writer.property` and work `(ordered a).work + k`. Introduction fails
to unify the conclusion of `FunctionWorkDepth.of_stmt` ending in `+ 2`.
With `k + (ordered a).work` introduction and ordered selection succeed.
Only the budget case remains. Its exact comparison, abbreviating the
two calls by W and R and the unchanged statement tail by T, is

```lean
-- W w = callCost Entries.program Entries.putId w
-- R r = callCost Entries.program Entries.fetchId r
-- T = primCodeSize (Prim.atom (Atom.var Var.here)) +
--   (primCodeSize (Prim.add (Atom.var Var.here) (Atom.nat 1)) + 2 +
--     (writeCodeSize + 2 + (R reader.price.val + (2 * fieldCount Ty.nat + 2))))
W (writer.price.val + k) + T ≤ k + 165
```

`ram_bound [ordered]` fails here. The right side no longer contains
`ordered`. By contrast, `(charged a k).work ≤ (ordered a).work + k`
closes with `ram_bound [charged, ordered]`. The expanded right side
retains `W writer.price.val + T + 2 + k`, so matching call overheads
and opaque body prices cancel.

## Exact obstruction and checked repair

I supplied both `callCost_eq_add` equations and simplified
`primCodeSize`, `writeCodeSize` and `fieldCount` directly. The failing
`omega` comparison cancels k. Its possible counterexample was

```lean
writer.price.val + W 0 + reader.price.val + R 0 ≥ 147
```

These four atoms have no arithmetic connection to the required 146
after introduction has reduced the right side to a numeral. Selection,
the reader input and depth are already settled. The following checked
rule leaves the existing calls intact.

```lean
private theorem extra {σ : List Signature} (p : Program σ) (i : Fin σ.length) (w k : Nat) :
    callCost p i (w + k) = k + callCost p i w := by
  rw [callCost_eq_add p i (w+k), callCost_eq_add p i w]
  omega
```

On the commuted caller the entire remaining case passed with

```lean
case budget =>
  rw [extra, Nat.add_assoc]
  exact Nat.le_refl _
```

The standalone equality `(charged a k).work = (ordered a).work + k`
passed with `simp only [charged, ordered, extra]` then `omega`. None
of these proofs unfolded the program or expanded the call implementation.
For an independent underfunding check, rewriting by this equality and
`show (ordered a).work = 167 from rfl` let `omega` prove
`¬ (charged a k).work ≤ 165 + k`. This concerns the inferred certificate,
without claiming a lower bound on every execution.

Prefer keeping the author's original work expression and comparing
the synthesized statement price plus two against it. The direct comparison
already works. For reduced numeric allowances the checked rule isolates
symbolic slack before comparing the common residual by conversion.

The first scratch attempt named an already discharged capacity case.
Removing it exposed the budget goal above. The final diagnostic was an
ordinary arithmetic failure. `#print axioms` for the rule, price equality,
direct comparison, underfunding proof and commuted caller reported only
`propext`, `Classical.choice` and `Quot.sound`. No public Lean edits.

## R92 ordered entry check

The new entry rule preserved the original allowance. In the chapter the
ordered certificate is named `budget a`, indexed by the original array.
I retained this name and used `(budget a).work + k` directly. The proof
uses `ram_source_calls_intro`, the ordered pairs with `charge k` and
`all_goals ram_bound [budget]`. No commutation, second synthesized budget
or extra arithmetic lemma was needed. The same store evidence, reader
offset and depth one remain in force.

The chapter's guarded refusal charges the writer `k + 1` while allowing
only `k` extra. In an unguarded private check both calls succeeded and
the budget comparison failed at
`W (writer.price.val + (k + 1)) + T + 2 ≤ (budget a).work + k`.
This isolates the missing unit and shows initialization is present.
The full edited chapter passed against the pinned `IntermediateCalls`
import in slot 2. Both `charge` and `chargedCaller` reported only
`propext`, `Classical.choice` and `Quot.sound` in scratch.
This check covered the ordered driver.

## Local selection

With the linked `LocalCalls` module, the private slot 2 twin of
`chargedCaller` passed with the same domain, depth and uncommuted work.

```lean
ram_source_calls_intro
ram_source_calls +local using [fetchTotal 1, charge k, reader.property, putTotal a]
all_goals ram_bound [budget]
```

The guarded refusal passed. An unguarded repeat with `charge (k + 1)`
reached the identical ordered budget comparison above and failed only
there. Both `charge` and the local caller reported only `propext`,
`Classical.choice` and `Quot.sound`. The guide keeps the ordered proof
alone since local selection adds no arithmetic obligations here.

# R92 · Local calls with a continuation-dependent cap

## Reapply

The private cut of [CallPrices](../../ComplexityDocs/Verification/CallPrices.lean)
kept the existing program, `raised`, `incCost`, `pass` and `expected`.
The increment promises only a greater cap and an unchanged heap. Each
traversal must use the snapshot on its own heap. No exact cap, new
domain fact or private proof adapter was introduced.

For arbitrary `slack : Nat`, this closes with the existing price formula.

```lean
example (slack : Nat) : FunctionWorkDepth program adjustId
    (adjust_onArgs (fun xs _ _ heap => xs.Contents heap a))
    (fun _ _ => expected a.size + slack) (fun _ _ => 2) := by
  ram_source_bounds_intro (xs n q)
  intro heap input
  ram_source_calls +local using [raised, incCost, boundedMap_total_frame, boundedMap_workDepth]
    via imports.Implementation.embedding simp [Array.size_map]
  case budget => exact Nat.le_add_right (expected a.size) slack
  case capacity => exact Nat.le_refl _
```

An explicit `change` confirmed the post-introduction target is
`EntryWorkDepth` with the full requested allowance. The second traversal
uses the mapped array, and only its size disappears from the price.

## Refusal checks

The first depth control accidentally kept the diagnostic `change` at
depth two. Removing that check and requesting one left the real
`case capacity` goal
`max (0 + 1) (max (1 + 1) (max (1 + 1) 0)) ≤ 1`.
Without the price rewrite, `StmtWorkDepth.call_seq_uniform` failed to
unify on the last traversal. With only `simp [Nat.add_zero]` the diagnostic
was `the continuation's work cannot be fixed before the call`. Its price
still contained `boundedMapBodyBound (Array.map (fun x => min (x + 1)
value✝) a).size`. Slack cannot make that local return escape its scope.

## Closed additions

The exact constructor is tried first. Inspecting the goal immediately
after direct introduction showed that `expected a.size + expected 0`
had become a statement allowance of `expected a.size + 318`. A separate
stress control with `expected a.size + 2 ^ 32` gave
`expected a.size + 4294967294`. These numerals are observations of
definitional reduction. Neither is needed as a proof coefficient.

For the first target, replace the two introduction lines with
`apply FunctionWorkDepth.of_entry` and `intro args heap input`.
The same call chain works, and `Nat.le_add_right (expected a.size)
(expected 0)` proves the full comparison. For the power, use
`generalize (2 ^ 32 : Nat) = slack` before the ordinary introduction.
Both approaches were checked. The explicit entry rule also avoids
generalizing anything else that happens to share the same numeral.

## Final arithmetic

Bare `ram_bound` on `case budget` reported `failed`. The actual left
side was the relocated increment call charge plus both expanded traversal
charges, sequence costs and buffer return, followed by initialization.
Both traversal sizes were already `a.size`. The right side was still
`expected a.size + slack`. Either of these closed the comparison.

* Use `ram_bound [expected, pass]` to expose the same sums.
* Use `change expected a.size ≤ expected a.size + slack` followed by
  `ram_bound`. This uses definitional equality without expanding code.

The private WSL checks ran under the exclusive slot 2 lock with
`LEAN_NUM_THREADS=1` and `lean -j2 Local.lean` on pinned public modules.
The diagnostic files included intentionally open goals and exited with
errors. Successful declarations `slackBound`, `explicitEntry`, `deferred`,
`named` and `reshaped` each printed only `propext`, `Classical.choice`
and `Quot.sound` under `#print axioms`. The failed bare arithmetic trial
is excluded. No settings, public proofs or launch requirements changed.

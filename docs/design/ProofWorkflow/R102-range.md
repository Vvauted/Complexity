# R102 Recursive measurements at successive range-update heaps

**Migrated `Visit.measured` with `middle` folded.** The bounded
arithmetic fallback closed the remaining midpoint word bound. One
induction uses the same three helper pairs in all three cases with
`recursive Visit.eval using [fit]` and `case budget => ram_bound [toll]`. No
`unfold`, `simp` or branch-specific rule remains in the proof.

The author still supplies the visit, the original safety hypotheses,
the bound `toll * n`, the induction and the three helper families.
No constructor fields, child pairs or intermediate heaps are named in
the proof. There is no private adapter. Both pushes precede the visit
on `h₂`. Its result reaches the visit on `h₃`, and the pull still uses
the two actual results on `h₄`. The child charges are `toll * nl` and
`toll * nr` inside the existing call costs. The parent keeps
`toll * (nl + nr + 1)` and depth `max dl dr + 1 + 1`. The coefficient,
`layer_le`, launch conditions and public theorem statements are unchanged.

## Midpoint bound resolved by the arithmetic fallback

After the local search update and before the arithmetic fallback, the
folded proof found **both** candidates. The first recursive call stopped
on `h₂`. The additional diagnostics at `RangeReady.lean:40:4` were

```text
?m✝ and Visit.eval: could not establish this part of the measured call premise
  middle lo✝ hi✝ < 2 ^ w
?m✝ and Visit.eval: measurement does not apply at this heap, width, limit, cursor or body
```

The first candidate matches the actual entry. A formal parameter of
the left induction hypothesis still requires a word bound for the
midpoint. The other hypothesis is for the right child on `h₃`.

Both `(try unfold middle at *)` and `case' split => unfold middle at *`
passed privately. With the new driver, the failed numeric premise alone
can expose `lo + (hi - lo) / 2`. The original word bounds suffice. The
entire folded file passed with no change to either child witness.

## First diagnostic

The private Windows-copy proof reached the first recursive call after
both pushes. With `middle` folded, `Range.lean:40:4` reported

```text
no pair for Beats.chminId on heap
  h₂✝
routePrice.property and route_eval: contract for another program or callee
lowerPrice.property and Lower.eval: no local witness fits the reached call
pullPrice.property and Pull.eval: no local witness fits the reached call
```

Only the explicit helpers appear. There is no candidate diagnostic for
either induction hypothesis paired with `Visit.eval`. The subsequent
kernel error about metavariables comes from the rejected proof. This
run gives no validation of the changed theorem. Instantiating assigned
terms in local declaration types in `r102-recursive2` resolved the
missing candidates. The folded midpoint issue above is separate.

## Refusal and validation

Clearing just `ihR` left the right source visit, the left measurement
and the full budget in scope. In both unguarded copies the first child
succeeded and the second stopped with `no pair for Beats.chminId on heap h₃`.
The unfolded run failed at `MissingRight.lean:44:4`. The folded run at
`AliasMissingRight.lean:43:4` reported
`local measurement ihL and Visit.eval: measurement does not apply at this heap, width, limit, cursor or body`.
Neither failure depended on resource limits.

The split-only proof first passed with an unnecessary tactic sequencing
warning. Naming the remaining `budget` goal removed the warning. The
final Windows file matched the checked folded copy byte for byte after
removing only the scratch axiom queries. It passed in private WSL slot 2
under the exclusive lock using the pinned imports, `LEAN_NUM_THREADS=1`
and `lean -j2` without setting changes. `#print axioms` reported only
`propext`, `Classical.choice` and `Quot.sound` for `Visit.measured`,
`Visit.executeAt`, `Visit.execute`, `Visit.price_le`, `layer_le`,
`storage_linear`, `price_affine`, `Visit.eval` and `chmin_total`.

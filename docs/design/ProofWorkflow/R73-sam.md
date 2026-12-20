# R73 suffix automaton source paths

## Probe and required interface

Use the real `SAM.extend_loop1.Body` at an entry from the walk. Keep
`Seen`, the walk, the final table and answer, and the separate progress
argument. Test the split path with its actual constructor premises,
initial table and loop postconditions. The six stores come directly from
`seen.copy qlt grow`. No compiler price, width or capacity is needed
to advance the source proof.

The desired input after destructuring the copy is the local successful
edge equation `loaded : h.read xs (4*p+2+b) = .ok q`, the six successful
write equations and the local comparisons. For the other reads the
author should be able to pass the following proof terms.

```lean
source_path using [seen.read (4*p) (by omega), seen.read (4*q) (by omega),
  seen.read (4*q+1) (by omega), seen.read (4*q+2) (by omega),
  seen.read (4*q+3) (by omega)]
```

All six reads are on `h`. The stores must use the chain
`h → h₁ → h₂ → h₃ → h₄ → h₅ → h₆`. In order they set the clone
length, link and both edges, then update the links of `q` and `f`.
The final assignment changes the redirect target to `q` on `h₆`.
The remaining witness has rank `r` and uses `kept` and `tail`.
The author still needs the reduction with `q ≠ 0` and proof of decrease.

The same observations occur on shorter paths. Direct and split share
the edge and both length reads. Install and redirect each use the edge
and the predecessor link on the old heap, then one store followed by
the assignment to `p`. Initialization uses the length at `4*last` on
the initial heap and one store at `4*f`. The done path needs a real
choice on `p = 0`. Only the nonzero branch reads the edge and uses
`stop.resolve_left zero`. A return must skip the fallthrough invariant.

## Entry and simplification

The entry is `⟨View.symm (target, p, xs, last, f, b, ()), h⟩`.
The first comparison accesses the second and fifth coordinates.
The ordinary `TotalWP` equivalences with explicit read and store facts
left the first condition as an `Atom.eval` on a freshly extended state.
`simp [Body, *]` reached equality of the two `entry … .locals.get`
projections. Unfolding `entry, View` expanded `Syntax.Core.projectedView`
and a nested chain of equivalences. The generated `view_symm_apply`
used by the existing readiness proof is a more focused alternative.

Even with the projection lemma, the length comparison reduced to
`a[4*p]?.getD 0 + 1 = a[4*q]?.getD 0`. Unfolding just the table
definitions with `simp only [len, link, arc, Nat.add_zero]` on the
facts left an `Array.getD` spelling that did not fire at this guard.
With `loaded` and all five other observations named locally, ordinary
simplification did succeed on the split constructor in isolation.

```lean
simp [len] at gap w₁
simp [link] at w₂
simp [arc] at w₃ w₄
simp [Body, entry, view_symm_apply, hp.ne, positive.ne', qpos.ne', *,
  CellTy.toValue, CellTy.ofValue]
```

The original existential witness and decrease proof worked unchanged.
For the initialization case in `certificate.advance`, naming the read,
running `simp [len] at w` and then
`simp [Body, entry, view_symm_apply, read, w, CellTy.toValue, CellTy.ofValue]`
also left precisely the existing witness. No helper was needed for
either simplification. They require local knowledge of the view, cell
conversions and table definitions and rewrite selected premises in place.

## Choice of tool

The original directional proof handles these definitions by conversion
but requires an explicit continuation at each administrative instruction.
`source_replay` works on evaluation equations with a known result.
`source_vc` expects a triple. Conversion through `TotalWP.iff_triple_action`
would still require handling the two continuations and the individual
heap observations. The measured arena path carries additional resource
premises. These are interface observations, not failed runs of those
tools. Here the useful general operation is to follow reached statements
by conversion while leaving the observations and both continuations
intact. The author can still choose the payload with `loaded`, supply
range proofs, choose an unresolved branch, and construct the next walk.

## Pinned WSL checks

In isolated slot 1 the full original `round` with the shared first test
left intact and ordinary simplification on split passed. This version
omits `Body` and `hp.ne` from the final simp call above. The independent
initialization substitution also passed in the full loop file against
the public round. Both scratch `#print axioms round` and
`#print axioms certificate` reported only `propext`, `Classical.choice`
and `Quot.sound`.

With the public Path import, direct imports of Entry and RankedLoop,
and one `source_path` per case after destructing the walk, root, install,
redirect and initialization reached the original witnesses. In the
first run, direct and split failed with the explicitly typed local
`loaded` shown above. In split the residual goal begins at the first
edge read, ahead of the comparison with zero. The same edge read
appears in direct. Both branches of done failed in that first log,
including the case with `zero : p = 0`. The short diagnostic excerpt
initially hid the second failure. A second invocation at a blocked
site gave `source_path expects a TotalWP goal`. The initial build did
not report the internal comparison. Passing `loaded` explicitly in
the hint lists let direct and split through. A later run with this
hint and the original done calls proved the whole round, including
all six stores. Its axiom report contained just the same three axioms.

## Migration and refusal checks

After the public assigned-metavariable fix, the original call shown
above passed with local `loaded`. No extra facts were needed to decide
the positive and zero tests, tight or gap. The only disjunction left
for the caller is `stop` on done. Both cases passed with the ordinary
`by_cases`. The nonzero branch uses the edge read and
`stop.resolve_left zero`. Root and both done exits and direct return
their exact contents. Install, split, redirect and initialization
still provide the original next walk and strict decrease. The consumer
does not normalize hypotheses or add private helpers. The two existing
`loaded` proofs still identify the read value with the next state.
The loop test, its `takeTrue` helper, the outer function proof and all
resource work are unchanged. Round imports Entry, RankedLoop and Path
directly. SourceRound remains available separately.

A private split test withheld the edge, gap and first two writes by
saving each proof behind a `True → …` implication and clearing the bare
fact. This is solely a test fixture. Each successive invocation stopped
at the specified operation. At each stop `fail_if_success source_path`
passed. Supplying the saved fact with `using` resumed from that point.

- A read at `4*p+1` did not justify the edge at `4*p+2+b`.
- With the correct edge and lengths but no gap, the trace reported
  `no direct evidence for Array.getD a (4 * p) 0 + 1 = Array.getD a (4 * q) 0`.
- Writing zero at the correct clone length address did not justify
  writing `len a p + 1`.
- Writing the correct link at the correct address on `h` could not
  replace the second store on `h₁`.

The last resumption reached the original witness with `kept` on `h₆`.
Only the two deliberately unusable scratch store hypotheses generated
unused-variable warnings. The first control placed after the namespace
lost the original option scope and hit maximum recursion depth on the
last witness. Running inside the existing Round scope passed without
changing a limit. In the successful joint scratch check, `#print axioms`
for `round`, `certificate` and `extend_total` each reported only
`propext`, `Classical.choice` and `Quot.sound`.

### Separate resumption diagnostic

In an independent scratch variant, withhold gap and the first two
stores as above, but delay constructing the edge proof until the
first stop. Use the split premises and entry with target zero.

```lean
source_path using [seen.read (4*p+1) (by omega)]
have loaded : h.read xs (4*p+2+b) = .ok q := by
  rw [← found]
  exact seen.read (4*p+2+b) (by omega)
```

The first trace identifies a missing successful observation at
`@Stmt.read`. The rewrite reported that it could not find `q` in a
target starting `TotalWP SAM.program (Stmt.read …)`, even though
`found : arc a p b = q` was present. After naming the length and
remaining three reads, another invocation reported
`source_path expects a TotalWP goal`. Removing the intervening
`fail_if_success` and using the original Round option scope
reproduced this failure. The test that constructs the proof before
the first invocation and supplies it on demand passed. The migrated
consumer constructs its observations up front as in the original proof.

## File validation

The two Windows files matched the intended proof texts. Fresh copies
compiled separately in isolated WSL slot 1 under the exclusive lock,
with `LEAN_NUM_THREADS=1` and `lean -j2`. Round produced a private
olean and Loop imported it under its original module name. The private
overlay contained the pinned Program, Entry, Table and Trace artifacts
and the new Round, with no SourceRound artifact. Both commands passed
without diagnostics. No public builds or registrations were run.

## Resumption retest after goal tag restoration

The public `r73-resume.log` reported success. The unchanged failing
scratch file then passed in locked WSL slot 1. After the wrong-index
read stopped at `Stmt.read`, the proof created `loaded` on the spot
with `rw [← found]; exact seen.read (4*p+2+b) (by omega)`. It named
the other five reads and called plain `source_path` again. This reached
the length comparison. No advance binding of `loaded`, explicit edge
hint, goal reshaping or private syntax was necessary.

The test still stopped for the absent length comparison and both
missing valid stores. Restoring those facts in order reached the
original witness. Only the deliberately unused `wrong` and `stale`
test hypotheses produced warnings. The axiom reports for `round`,
`certificate` and `extend_total` were unchanged. This resolves the
separate resumption diagnostic above.

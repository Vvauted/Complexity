# R46 guide review

## Control before publication

The assigned client is the existing decimal encoder in
[`WorkDepth.lean`](../../ComplexityDocs/Verification/WorkDepth.lean).
The planning weights for heap, fact reuse, calls, control flow, bounds
and diagnostics were 25/25/20/15/10/5. This guide checks reuse across
two different calls and the arithmetic interface. It makes no claim
about heap automation or measured time allocation.

In WSL at the supplied 7146672 baseline, I preserved `Original.lean` in
`~/complexity-loop-night/agents/r46-guide` before any manual edit.
`Baseline.lean` adds goal inspection after each paired step and
`#print axioms` for all eleven private theorems. `baseline.log` preserves
the full comparisons. I used the pinned public `lake env printenv LEAN_PATH`,
`LEAN_NUM_THREADS=1` and `flock "$HOME/.complexity-loop-second.lock" lean -j2 Baseline.lean`.
Exit 0. Only the inspection tactics produced unused-tactic warnings.
The two leaf depth proofs use `propext` and `Quot.sound`. The other nine
also use `Classical.choice`.

Here are the four targets with line breaks adjusted. The two wrapper
instructions are already outside these statement bounds.

```lean
primCodeSize (Prim.lt (Atom.var Var.here) (Atom.nat 10)) +
  (primCodeSize (Prim.add (Atom.var Var.here.there) (Atom.nat 48)) +
    (2 * fieldCount signatures[packId].result + 2) + 3) ≤
  if (Env.cons n Env.empty).get Var.here < 10 then 15 else twoDigits
0 ≤ if (Env.cons n Env.empty).get Var.here < 10 then 0 else 1

primCodeSize (Prim.lt (Atom.var Var.here) (Atom.nat 10)) +
  (callCost program tensCodeId 21 +
    (callCost program unitsCodeId 20 +
      (primCodeSize (Prim.mul (Atom.var Var.here.there) (Atom.nat 256)) +
        (primCodeSize (Prim.add (Atom.var Var.here) (Atom.var Var.here.there)) +
          (2 * fieldCount signatures[packId].result + 2)))) + 2) ≤
  if (Env.cons n Env.empty).get Var.here < 10 then 15 else twoDigits
max (0 + 1) (max (0 + 1) 0) ≤
  if (Env.cons n Env.empty).get Var.here < 10 then 0 else 1
```

The private setup includes four separate leaf proofs, two pairing
constructors, the `twoDigits` formula and separate `packCost` and
`packDepth` demonstrations. The latter two are independent controls,
outside the dependency chain of `packPair`. Its body took 12 nonblank
lines including entry, introductions, the split, `large`, two structural
steps, four simplifications and two reflexivity proofs. The author
supplied `primCodeSize` twice and `Nat.add_assoc` once. Both depth goals
used the branch fact. The call prices stayed symbolic.

`checkDomain` rejects a different domain, slot or absent proof.
`checkLimits` rejects a cost-only certificate and uses explicit
arithmetic and decision procedures for the two shortfalls.
An additional locked `Sibling.lean` control (exit 0, inspection warning)
left the two comparisons against `twoDigits` and `1` followed by a
pre-existing `1 ≤ 1`. This makes unintended sibling closure observable.

## Author workflow and failures

The manual imports the public `BoundArithmetic` module. The author still
chooses the split, supplies the two leaf contracts with their domains
and states the budget. The step handles both comparisons on each path.
The single-resource proofs, pairing constructors and arithmetic definition
remain available. There is no extra private helper, local tactic, program
unfolding rule or change to the program, theorem statements or domains.

On the first public driver, `simp [digit]` worked on the short arm.
On the long arm `simp [digit, twoDigits]` left both original comparisons.
In `Strict.lean`, calling `ram_bound` on each showed that arithmetic saw
`if False then 0 else 1` and the analogous work expression as atoms.
Adding `ite_false` explicitly worked in `Hint.lean`. The published driver
now includes `ite_true` and `ite_false`. The manual uses
`simp [digit, twoDigits]` on the long arm. The only definition
supplied is `twoDigits`. No compiler size or arithmetic association lemma
is needed in `packPair`.

## Validation and remaining obligations

All checks used the same isolated WSL directory, environment and exclusive
lock as above, one Lean process at a time. The three intentionally open
examples appended to `Hint.lean` produced exit 1 as expected. Each left
only the indicated goal after the public paired step.

* With the upper premise cleared, both resource passes shared `n < 100`.
* With function work `(twoDigits - 1) + 2`, the original long-arm work
  expression above had to be at most `twoDigits - 1`. Depth closed.
* With depth zero, work closed and `max (0 + 1) (max (0 + 1) 0) ≤ 0` remained.

In the checked `checkLimits`, omitting the upper premise prevents completion.
The correct proof keeps the input conjunction and supplies `range.2` at
the open call premise. A syntactic guard there rejected two presentations
of `n < 100` that printed identically. `show n < 100` checks definitional
equality. The two outer inequalities from `StmtWorkDepth.mono` are checked
syntactically in order. The strict tactic must fail on each reduced allowance
and succeed on the full one. A cost-only second certificate is rejected.
The separate domain and slot controls still run.

The locked `lean -j2 Updated.lean` checked the revised manual with all
existing controls and scratch `#print axioms` commands. It exited 0 without
warnings. Both long-arm comparisons closed with the branch fact and budget
definition alone. `Updated.log` shows only `propext` and `Quot.sound` for `tensDepth` and
`unitsDepth`, plus `Classical.choice` for the other nine theorems.
Failed elaborations were excluded from the axiom check. The Windows
manual passed `git diff --check` with a line-ending notice.

These conditional bounds still require a successful realization.
Termination, word safety and storage need separate evidence. The guide
does not test mutable heap transport or recursive progress. Shared builds
and library changes belong to the coordinator.

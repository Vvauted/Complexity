# R86 projection controls

## Outcome

The pinned `r86-projection` tactic passed the positive cases and
rejected the mismatches in isolated WSL slot 1. No unexpected proof
was accepted. One unsupported function domain gave only `failed`.
The rejected goal and the available measurement for that case are

```lean
example {fn : Fin signatures.length} {args : Env signatures[fn].params} {heap : Heap}
    (run : ArenaReturns program w limit depth (program.body fn) ⟨args, heap⟩ cursor last bound) :
    FunctionWorkDepth program fn (fun _ _ => True)
      (fun _ _ => bound + 2) (fun _ _ => depth) := by
  ram_from_measurement using run
```

With the same `run`, an exact domain identifying both `args` and
`heap` is supported. For a general domain the caller needs a way to
produce a measurement for every admissible input. A diagnostic naming
the required exact domain would help here.

## Positive controls first

Inspected FromMeasurement, WitnessWidth and the public measurement
and function interfaces. The first test derived a real measured
literal return directly from `ArenaMeasured.ret` and used the tactic
to choose the local word width. No numerical price is supplied to
the literal semantics.

```lean
private theorem literal (program : Complexity.Language.Program signatures)
    (entry : Complexity.Language.State Γ) (n w limit depth cursor : Nat)
    (fits : n < 2 ^ w) :
    ArenaReturns program w limit depth (.ret (.nat n)) entry cursor cursor 4 :=
  ArenaMeasured.ret fits ⟨_, rfl, rfl, Nat.le_refl _⟩

private theorem literalBound (program : Complexity.Language.Program signatures)
    (entry : Complexity.Language.State Γ) (n : Nat) :
    StmtWorkDepth program (.ret (.nat n)) entry 4 0 := by
  ram_from_measurement using literal
```

The following also passed before testing the corresponding refusals.

- A proof record required a strict scalar bound, a weak size bound and
  both strict and weak families over `i < a.size`, with the proof of
  the index bound used in `a[i]`. One application handled arbitrary
  arrays, including empty arrays. The rule quantified over the width,
  arena limit and cursor. Neither a maximum nor a width was supplied.
- For an existing `∃ word, ArenaReturns …`, destruct the existential
  and give the tactic the resulting measurement. Its width stays local.
  Supplying the still-packed existential is a separate negative test.
- An exact function domain `fun env h => env = args ∧ h = heap`
  used a body measurement requiring `bound < 2 ^ w`. The function
  conclusion retains the same internal depth and charges `bound + 2`.
- The literal two at fixed width two passed. A rule with a hidden
  parameter requiring `x = 7` passed when applied to seven explicitly.
  A measurement paired with `True` passed after selecting its proof
  field. A contents premise passed with the exact local observation.

## Direct diagnostics

Each negative was first run as an ordinary attempted proof to check
where it failed. The final harness also checked the refusals using
`#check_failure`. No expected failure involved a heartbeat limit,
timeout, recursion limit, panic, missing import or parser error.

| Attempt | First observed diagnostic or obligation |
| --- | --- |
| Change the program, statement, heap while retaining locals, arbitrary price, lower work, or lower depth | `measurement does not match the statement, entry, work or depth` with supplied and expected judgments |
| Charge three for the actual literal return | The same mismatch, showing four against three |
| Change only the heap in an exact function domain | The same mismatch at the opened body with identical arguments and different heaps |
| Use a single measured entry on the entire function domain | `failed`, reproduced above |
| Supply only one initialization instruction | Applying `FunctionWorkDepth.of_stmt` fails to unify with `bound + 1` |
| Unbounded family `∀ i : Nat, i < 2 ^ width` | Unproved measurement premise `∀ (i : ℕ), i < 2 ^ 1`. The tactic did not manufacture a finite range |
| Missing contents | Unproved `xs.Contents entry.heap a` |
| Packed existential or conjunction with no selected measurement | `expected a measured return` with the supplied type |
| Literal two at fixed width one | Unproved `2 < 2 ^ 1` |
| Rule sharing its width with its work, targeted at work one | The same unproved `2 < 2 ^ 1`. The requested work fixed the width |
| Undetermined entry, work or depth in the goal | `the statement entry, work and depth must be determined` |
| Hidden natural parameter with a proof constraint | `supply the missing measurement data explicitly` with type `ℕ` |
| Request another arena width or a realization at width zero | `expected StmtWorkDepth or FunctionWorkDepth at an exact input` |

The literal return, record projection, exact function projection and
existential elimination were all checked with `#print axioms`.
Each reported only `propext`, `Classical.choice` and `Quot.sound`.

## Harness details

The first attempt at leaving an existential witness undetermined used
an anonymous hole that failed during elaboration before the tactic.
That attempt did not count. The replacement named both subgoals,
ran the tactic on the dependent judgment before choosing the data,
and exposed the intended tactic diagnostic in all three cases.

The first guarded harness warned about unused binders in rejected
terms. Using underscored names for those binders left the assertions
unchanged. The final combined file passed without warnings. All checks
used the public pinned imports, the shared exclusive lock,
`LEAN_NUM_THREADS=1` and `lean -j2`. No limits, program declarations,
launch conditions or compiler constants were changed. All Lean files
were confined to private scratch.

## Retest on r86-users

The non-exact domain diagnostic is fixed. The same body measurement
passed for the exact arguments and heap. Changing only the domain to
`fun _ _ => True` produced the following error at
`ram_from_measurement using run`. An exact `#guard_msgs` check passed.

```text
expected an exact function input. Introduce the arguments and use ram_from_measurement on the statement.
```

The original 22 refusals and a new outer function price test were also
run as ordinary proof attempts. Each gave the intended error after
the goal was elaborated. The unknown statement entry, work and depth,
and the new unknown function price all reported
`the function or statement bound must be determined`. In the new case
the proof opened an existential price and attempted the dependent
function goal before assigning the witness. After the refusal, assigning
`bound + 2` explicitly and retrying the same tactic on the same goal
succeeded. The tactic left the outer choice to the caller.

The positive and guarded checks passed without warnings under the same
pinned settings and exclusive slot 1 lock. No unrelated errors, timeouts
or heartbeat failures occurred. The four axiom reports were unchanged.

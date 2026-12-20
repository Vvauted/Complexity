# R46 · Trailing recursive read

## Scope and control

Check the public arithmetic interface against `WorkDepth.bounds` for
`Trailing.count`. Preserve the executable definition, `run`, `core`, `input`,
the budget-free evaluation proof and the paired statement. The coordinator
owns library changes and builds. This check concerns reuse of the recursive
contract and the boundary between arithmetic and heap evidence.

The initial WSL check used the supplied public library at 7146672. Scratch
files and reports are isolated in `agents/r46-trailing` under the WSL checkout.
Checks use its Lake environment, `LEAN_NUM_THREADS=1` and
`flock "$HOME/.complexity-loop-second.lock" lean -j2` on one file at a time.
`Original.lean` passed. Scratch `#print axioms` for both `WorkDepth.count_eval`
and `WorkDepth.bounds` listed only `propext`, `Classical.choice` and `Quot.sound`.

## Goals before arithmetic

`Goals.lean` inserted `all_goals trace_state` immediately after each
`ram_source_bounds_step`. The proof passed with unused-tactic warnings for
the diagnostic commands. The following excerpts abbreviate primitive operands.

* Zero leaves `primCodeSize (…) + (2 * fieldCount signatures[countId].result + 2 + 3) ≤ core (run values key 0)`
  and `0 ≤ run values key 0`.
* A hit with `using [ih]` first leaves
  `i + 1 - 1 = i ∧ xs.Contents heap values ∧ i + 1 - 1 ≤ values.size`.
  The work goal contains `callCost program countId (core (run values key i) + 2)`
  inside the costs of two tests, subtraction, a read, addition, return and
  control. Its right side is `core (if some values[i] = some key then run values key i + 1 else 0)`.
  Depth is `max (run values key i + 1) 0 ≤ if some values[i] = some key then run values key i + 1 else 0`.
* A miss retains a maximum over the two stopping paths and the same
  conditional work bound. Depth has `max 0 0` on the left and the same
  conditional run length on the right. No recursive precondition occurs.

## Failure probes

The original hit proof splits the call once with `callCost_eq_add`, changes
the result width to one by conversion, simplifies with `hit`, `core`,
`Nat.add_mul` and compiler sizes, then uses `omega`. No private helper is
involved. The stopping cases use closed decisions after selecting the branch.

In `Direct.lean`, ordinary simp reduced `countId` to `0` before matching the
supplied width equality. Even `simp [signatures, …]` in `Compact.lean` left
a projected list lookup under `fieldCount`. Linear arithmetic treated the
width as a variable that could be at least two. Reduce the closed width
by definitional equality while keeping `callCost program countId 0` abstract.
Splitting that zero-body charge again would reproduce the same term.

`Short.lean` used `refine Nat.le_trans ?_ (Nat.sub_le _ 1)` independently
on the two actual hit comparisons after supplying the recursive precondition.
Both arithmetic proofs failed as expected. Writing `r = run values key i`,
the hit costs `core r + callCost program countId 0 + 36 = core (r + 1)`
and requires depth `r + 1`. Both are positive, so subtracting one makes
each target false. Axiom reports from rejected files are excluded.

## Public interface and remaining obligations

The focused import now selects `BoundArithmetic`. In `Candidate.lean`,
`ram_source_bounds simp [run, core]` closed the empty case and
`ram_source_bounds simp [hit, core]` closed the miss. On a hit,
`ram_source_bounds using [ih] simp [hit, core, Nat.add_mul]` left only the
shared recursive precondition. The existing `⟨rfl, seen, Nat.le_of_lt hi⟩`
discharges it at the actual heap. The application supplies no width
conversion, compiler sizes, explicit call split, private adapter, helper
declaration or local macro. The library reduces widths and derives call
equations from the compiler. The fixed charge stays symbolic.

* `Hints.lean` omitted `Nat.add_mul`. The depth comparison closed. After
  the precondition the original hit budget remained intact. The author
  needs distributivity to relate `(r + 1) * (callCost program countId 0 + 36)`
  to the recursive term. Keep this hint explicit to avoid expanding
  unrelated products.
* `Missing.lean` omitted `using [ih]`. The tuple proof then encountered
  a call execution obligation. The call's `StmtDepthBound`, undetermined
  costs and depth remained visible. A diagnostic suggesting a paired
  certificate at a stuck call would help here.
* `Strict.lean` passed. On each actual hit comparison, `fail_if_success`
  guarded the one-unit reduction above followed by `ram_bound`. The same
  tactic then closed the original goal with `[hit, core, Nat.add_mul]`
  for work and `[hit]` for depth.

The final Windows source copied into scratch as `WorkDepth.lean` matched
the candidate with the same appended checks. It passed, as did the
candidate and strict controls. In all three, `#print axioms` for
`WorkDepth.count_eval` and `WorkDepth.bounds` reported only `propext`,
`Classical.choice` and `Quot.sound`.

The induction, argument setup, prefix bound, heap read, suffix equation,
branch split and mathematical budget remain author work. Evaluation still
uses no budget. The paired theorem assumes successful realizations and
counts internal calls for depth. It supplies neither launch readiness nor
a physical space bound. Shared builds remain with the coordinator.

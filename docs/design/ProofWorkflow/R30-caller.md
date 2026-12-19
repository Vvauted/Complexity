# R30 caller · phase one freeze · 2026-12-20

## Design and ownership

Caller author owns this record and `Examples/Language/CallObservations.lean`.
The coordinator owns the proposed continuation tactic. This baseline uses
existing public rules only. The reference split is 25% heap/frame, 25%
proof reuse, 20% calls, 15% control flow, 10% resource bounds and 5%
diagnostics/docs. This exercise prioritizes the first three together.
The independent traversal and its scalar helper already have contracts.
Interleave writes to two disjoint views with a scalar call, then revisit
the first view. This requires a genuine intermediate snapshot and frame
in each direction. The views may share storage. Neither array must be nonempty.

## Frozen consumer

The following is the entire checked file, including all proofs. Keep the
program, hypotheses, propositions, depth, cursor and inferred charge fixed
for comparison. Only the continuation proof work is a replay candidate.

```lean
import Examples.Language.MapContract
import Complexity.Computability.Ram.Compiler.Language.Program.WordHeadroom

/-!
# Raising a shared cap between in-place traversals

The second view receives one pass at the raised cap. The first receives
two passes, with a write to the disjoint view between them.
-/

namespace Complexity.Language.Examples.Traversal

open Ram.LanguageCompiler Complexity.Program

source_program Ramp importing Implementation where
  def sweep (xs : Buffer Nat) (ys : Buffer Nat) (cap : Nat) : Buffer Nat := do
    Implementation.boundedMap xs cap
    let next ← Implementation.increment cap
    Implementation.boundedMap ys next
    Implementation.boundedMap xs next
    return xs

/-- Both views are observed at the heap of the returned handle. -/
theorem sweep_total (a b : Array Nat) :
    Ramp.sweep_contract
      (fun xs ys _ heap => xs.Contents heap a ∧ ys.Contents heap b ∧ xs.Disjoint ys)
      (fun xs ys cap _ out finish => out = xs ∧
        xs.Contents finish ((a.map fun x => min (x + 1) cap).map fun x =>
          min (x + 1) (cap + 1)) ∧
        ys.Contents finish (b.map fun x => min (x + 1) (cap + 1))) := by
  apply (Ramp.sweep_total_iff _ _).mpr
  rintro xs ys cap heap ⟨left, right, sep⟩
  obtain ⟨first, run₁, updated, frame₁⟩ := boundedMap_eval_frame xs cap left
  obtain ⟨second, run₂, changed, frame₂⟩ :=
    boundedMap_eval_frame ys (cap + 1) (frame₁ ys b sep right)
  obtain ⟨finish, run₃, final, frame₃⟩ :=
    boundedMap_eval_frame xs (cap + 1) (frame₂ xs _ sep.symm updated)
  refine ⟨xs, finish, ?_, rfl, final, frame₃ ys _ sep changed⟩
  rw [Ramp.sweep_eq]
  simp only [increment_eval, ExceptT.bind, ExceptT.bindCont, ExceptT.pure, ExceptT.mk,
    Bind.bind, Pure.pure, StateT.bind, StateT.pure, run₁, run₂, run₃, Part.bind_some]

/-- Infer the body budget before choosing the cap, views, heap or machine. -/
def sweepCharge (a b : Array Nat) : { bound : Nat //
    ∀ {w capacity cursor : Nat} (xs ys : Buffer .nat) (cap : Nat) (heap : Heap),
      xs.Contents heap a → ys.Contents heap b → xs.Disjoint ys →
      xs.length < 2 ^ w → ys.length < 2 ^ w → cap + 1 < 2 ^ w →
      (∀ i (hi : i < a.size), a[i] + 1 < 2 ^ w) →
      (∀ i (hi : i < b.size), b[i] + 1 < 2 ^ w) →
      ArenaReturns Ramp.program w capacity 2 Ramp.sweepBody
        ⟨Ramp.sweep_args xs ys cap, heap⟩ cursor cursor bound } := ⟨_, by
  intro w capacity cursor xs ys cap heap left right sep hx hy room ha hb
  have hw : 0 < w := by
    by_contra! zero
    simp [show w = 0 by omega] at room
  apply ArenaReturns.mono
  arena_invoke_fixed contract (mapContract hw a ha) via Ramp.imports.Implementation.embedding
  rintro _ first ⟨updated, frame₁⟩ _
  have other : ys.Contents first b := frame₁ ys b sep right
  arena_invoke_fixed contract
    (FixedContract.mk (increment_realizable (w := w)) increment_total increment_costBound)
    via Ramp.imports.Implementation.embedding
  rintro next middle ⟨value, same⟩ _
  subst next middle
  arena_invoke_fixed contract (mapContract hw b hb) via Ramp.imports.Implementation.embedding
  rintro _ second ⟨_, frame₂⟩ _
  have again := frame₂ xs _ sep.symm updated
  arena_invoke_fixed contract (mapContract hw (a.map fun x => min (x + 1) cap)
    (map_succ_lt_of_le room fun _ _ => Nat.min_le_right _ _))
    via Ramp.imports.Implementation.embedding
  intro _ finish _ _
  arena_return_step
  simp only [Array.size_map]
  exact Nat.le_refl _⟩

/-- Three standalone calls, one value call and the returned buffer descriptor. -/
theorem sweepCharge_eq (a b : Array Nat) :
    (sweepCharge a b).val =
      let pass := fun n => callCost Ramp.program
        (Ramp.imports.Implementation.map.toFun Implementation.boundedMapId) (boundedMapBodyBound n)
      pass a.size + 2 +
        (callCost Ramp.program (Ramp.imports.Implementation.map.toFun Implementation.incrementId) 10 +
          (pass b.size + 2 + (pass a.size + 2 + (2 * fieldCount (.buffer .nat) + 2)))) := rfl

/-- The same measured return witnesses both updates and the price. -/
theorem sweep_measured {w capacity cursor : Nat} {a b : Array Nat}
    {xs ys : Buffer .nat} {cap : Nat} {heap : Heap}
    (left : xs.Contents heap a) (right : ys.Contents heap b) (sep : xs.Disjoint ys)
    (hx : xs.length < 2 ^ w) (hy : ys.length < 2 ^ w) (room : cap + 1 < 2 ^ w)
    (ha : ∀ i (hi : i < a.size), a[i] + 1 < 2 ^ w)
    (hb : ∀ i (hi : i < b.size), b[i] + 1 < 2 ^ w) :
    ArenaMeasured Ramp.program w capacity 2 Ramp.sweepBody
      (fun finish control last steps =>
        control = .returned xs ∧ last = cursor ∧ steps ≤ (sweepCharge a b).val ∧
        xs.Contents finish.heap ((a.map fun x => min (x + 1) cap).map fun x =>
          min (x + 1) (cap + 1)) ∧
        ys.Contents finish.heap (b.map fun x => min (x + 1) (cap + 1)))
      ⟨Ramp.sweep_args xs ys cap, heap⟩ cursor := by
  have total := FunctionTotal.wp (sweep_total a b)
    (Ramp.sweep_args xs ys cap) heap ⟨left, right, sep⟩
  apply ArenaMeasured.of_totalWP_post total
  apply ArenaMeasured.mono_post ((sweepCharge a b).property
    xs ys cap heap left right sep hx hy room ha hb)
  rintro finish _ _ _ ⟨value, rfl, rfl, cost⟩ ⟨eq, observations⟩
  exact ⟨congrArg Control.returned eq, rfl, cost, observations⟩

end Complexity.Language.Examples.Traversal
```

## Accounting

* Source totality uses three framed evaluations, the public increment equation
  and three frame applications, including preservation of the second output.
  No width, capacity or budget premise enters totality.
* In `sweepCharge`, four explicit imported invocations use three map
  contracts and one inline public contract constructor. Four continuation
  introductions cover 16 binder positions (value, heap, post, range).
  Three postcondition patterns destructure conjunctions. Five leaves are
  named (updated contents, two frames and two equalities). One leaf and
  the entire last post are discarded. No result range is explicitly used.
  One `subst` command substitutes two variables. The value substitution
  normalizes the raised cap, whose range was also available directly.
  Only the scalar call justifies heap substitution.
* Two explicit frame transports reestablish the next view, once with
  symmetry. The final traversal uses the first mapped snapshot and
  `map_succ_lt_of_le` with the minimum bound. The input guarantees
  headroom even before clipping. Width positivity follows from cap
  headroom. Argument fits, depth and routine arithmetic use the existing
  call rules. One `arena_return_step` handles the return.
* One monotonicity application, a size rewrite and reflexivity remove
  cap dependence without price slack. The definitional price check
  retains three standalone sequencing charges, the imported increment
  with function bound 10, both passes over the first size, one over
  the second and the buffer return. This is a body upper bound.
* Publication uses the source WP and measured postcondition rules once
  each plus one explicit outcome unpacking and repacking. Zero private
  adapters, zero custom tactics and zero new callee proofs.

## Checks and first failures

Direct WSL Lean with the private r30-caller cache, shared flock, one
thread environment and `-j2`. The sandbox denied WSL access, so the
same command ran with escalation. Grouped source binders initially failed
to parse. Splitting them preserved the source parameters. The first
well-formed proof failed unification at the fourth call because the mapped
size mentioned a cap introduced after the uniform witness. Explicit
`refine ArenaReturns.mono ?_ ?_` failed to infer implicit bounds.
`apply ArenaReturns.mono` allowed local inference followed by
`Array.size_map`. The price identity then checked by reflexivity.
Direct command times in seconds including lock and setup were 10.19,
14.25, 23.42, 13.83 (price passed), 21.98 (complete file passed,
exit 0). No aggregate build. Times are diagnostic only.

## Limits and follow-up

The body result assumes both observations, disjointness, representable
lengths and all increment bounds. No launch, physical footprint or
exact path time is claimed. Preserve these premises even where a
particular input permits weaker ones. In replay distinguish conjunction
projection from the two mathematical frame applications. A separate
future improvement could normalize proved size identities before
assigning uniform prices. No replay or negative boundary suite was run
in this phase.

## Phase two · driver30a replay

Synced the supplied `.lake/` into the private r30-caller scratch and
imported `Complexity.Computability.Ram.Compiler.Language.Arena.Measured.Resume`.
Compared the checked file against the complete freeze above. Only the
import and continuation steps of `sweepCharge` changed. All four calls,
their evidence, the source proof, the quantity inferred before the
machine arguments, the depth, both cursor indices, `sweepCharge_eq`
including its `rfl` proof and the full `sweep_measured` proof remain intact.

### First failure and recovery

The direct four-resume replay failed at the second invocation with
`arena_invoke_fixed expects a measured return`. The subsequent price
errors followed the failed definition. A temporary goal inspection
after the first resume showed `ArenaMeasured` with the existential
return postcondition and open price. The named post was a conjunction
of mapped contents and the outside frame. The next tactic checks for
the syntactic head `ArenaReturns`. Removed the inspection and used
`change ArenaReturns _ _ _ _ _ _ _ _ _` at each of the three boundaries
before another call. This is definitional conversion. Only the first
boundary was isolated as a failure. The final resume closed the return.

### Author work in the measured continuations

| Operation | Frozen | Replay |
| --- | ---: | ---: |
| Imported invocations | 4 | 4 |
| Resume commands | 0 | 4 |
| Manual introduction commands / binder slots | 4 / 16 | 0 / 0 |
| Explicit names on resume commands | 0 | 8 |
| Conjunction patterns / named leaves | 3 / 5 | 0 / 0 |
| Explicit field projections | 0 | 3 |
| Manual substitution commands / variables | 1 / 2 | 0 / 0 |
| Frame applications | 2 | 2 |
| Explicit return steps | 1 | 0 |
| Goal head conversions | 0 | 3 |
| Private adapters | 0 | 0 |

Two named resumes expose `post₁` and `post₂`. The other two use the bare
form. The frame applications still read `post₁.2 ys b sep right` and
`post₂.2 xs _ sep.symm post₁.1`. Thus three observation leaves are
still used manually. In particular, changing the goal head cannot
restore observations across writes. The increment continuation no
longer needs either equality unpacked by hand. Its result substitution
was dispensable for range checking, so success alone does not establish
that the tactic applied it. The scalar heap equality enables reuse of
the first frame. The two width arguments for the snapshots, cap
headroom, final mapped bound and price normalization still apply.
The source proof retains three frame applications. Publication retains
the original outcome unpacking. Counting only continuation lines,
eight became nine with the three conversions included.

### Checks and next step

The complete direct WSL Lean check and a subsequent scratch
`lean -j2 --stdin` import both exited 0 under the shared lock with
`LEAN_NUM_THREADS=1`. Each of `sweep_total`, `sweepCharge`,
`sweepCharge_eq` and `sweep_measured` reported exactly
`[propext, Classical.choice, Quot.sound]` under `#print axioms`.
No library or driver changes. A general improvement would preserve
the `ArenaReturns` head at effect boundaries so successive public
steps compose without conversions. Frame transport still requires
separation evidence.

## Phase three · driver30b replay

Synced `driver30b/.lake/` into the same private WSL scratch. Starting
from checked A, removed only the three `change ArenaReturns` lines.
This reconstructs the direct replay that failed on A. The phase-one
comparison shows only the Resume import and continuation edits. The
source, all assumptions, four imported contracts, complete publication
proof and definitional price identity are unchanged.

B passed on the first attempt. All three transitions into the next
`arena_invoke_fixed` worked directly, including the value-returning
increment followed by a standalone write. The last resume handled the
buffer return. This checks this fixed-contract chain only.

| Author work | Frozen | A | B |
| --- | ---: | ---: | ---: |
| Imported invocations | 4 | 4 | 4 |
| Resumes (named / bare) | 0 / 0 | 2 / 2 | 2 / 2 |
| Names supplied to resumes | 0 | 8 | 8 |
| Manual continuation introductions / binder slots | 4 / 16 | 0 / 0 | 0 / 0 |
| Conjunction patterns / named leaves | 3 / 5 | 0 / 0 | 0 / 0 |
| Explicit field projections | 0 | 3 | 3 |
| Manual substitution commands / variables | 1 / 2 | 0 / 0 | 0 / 0 |
| Frame applications | 2 | 2 | 2 |
| Explicit return steps | 1 | 0 | 0 |
| Goal conversions | 0 | 3 | 0 |
| Private adapters | 0 | 0 | 0 |
| Continuation lines excluding calls | 8 | 9 | 6 |

Use a named resume when a later frame needs the postcondition. Here
`post₁.2` carries the second input forward, and `post₂.2` transports
`post₁.1` using reversed separation. The remaining two resumes need
no names. Outside these six lines the measured proof still introduces
the input once, derives width positivity, applies monotonicity once,
supplies three map snapshots and one scalar contract with four
embeddings, proves mapped headroom once, then rewrites mapped size
and closes by reflexivity. Source totality still uses three frame
applications. Publication still combines two certificates and unpacks
the outcome once.

The direct module check and the separate scratch import with
`#print axioms` ran sequentially with the shared lock, `lean -j2`
and `LEAN_NUM_THREADS=1`. Both exited 0. Each of `sweep_total`,
`sweepCharge`, `sweepCharge_eq` and `sweep_measured` reported exactly
`[propext, Classical.choice, Quot.sound]`. The earlier A failure
remains recorded above. No driver changes or new negative cases.

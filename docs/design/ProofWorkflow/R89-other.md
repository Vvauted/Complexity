# R89 independent consumer — suffix automaton extension

## Evidence from the existing proof

Under `Examples/Language/SuffixAutomaton`, `Representation/Path.lean` defines
`Reads a t b ps` for the remaining suffix path. Each member retains its
link and its arc for letter `b` relative to the original table `a`.
`Reads.split` transports that fact from the **current** table `t` to
`clone t f p q`. Both `Representation/Exact.lean` and
`Representation/Fields.lean` use this handoff to enter the redirect scan.

`Machine/Trace.lean` writes all four fields of row `f+1`, then the links
of `q` and `f`. The proof replays all six `away` rewrites separately at
`4*s+1` and `4*s+2+b`. The author proves `s < f` by path activity and
`s ≠ q` from `len a s ≤ len a p < len a q`. Keep these arguments and
`b < 2`. A previously visited row may already have changed arcs.
`Reads.advance` also drops the visited head, so its surviving domain shrinks.

## Recommendation

Use `simp (disch := omega) only [away]` after exposing the clone
and field offsets, then use the two original equalities.
The chain is nested pure `put` terms with no transition hypotheses
for a selection tactic to follow. `Seen.copy` in `Machine/Table.lean`
separately witnesses the actual heaps. `Heap.PreservesOutside.trans_union`
and `heap_frame` already address physical frames.

If a shared rule is built, test one observation at row `s` with payload
`(link, selected arc)` for fixed `b`. A clone summary outside
`{f+1, q, f}` can transport the pair once. Require matching intermediate
tables and explicit exclusion. Reject dropping the length comparison
when protecting the link at `q`, or claiming an untouched whole row
from `Reads`. A fresh adapter for each field write would recreate the
original work. Prefer ordinary simplification here unless a reusable
summary also pays off across separate transitions.

## Private slot 1 check

The first spelling `simp only (disch := omega)` failed with
`unexpected token '('; expected command`. With the original hypotheses,
the proofs of `Reads.split` and `Reads.advance` both finish after deriving
the row exclusions and obtaining the original pair `⟨l,d⟩`.

```lean
simp (disch := omega) only [clone, link, arc, away]
exact ⟨l,d⟩
```

Omit `clone` for advance. In `prepared_old`, after the existing paint
lemmas and field unfolding, reflexive equalities simplified to `True`
so the old `rfl` components failed. Adding `and_self` to `[away]` closed
the conjunction. In `clone_lower` and `clone_top`, the same simplifier
with `[away]` replaced each counted series of rewrites. Keep the existing
private `read_put` for potentially changed cells, its capacity proofs,
the conditional link analysis and the binary column split. No new helper
or general frame procedure was needed.

The combined negative and positive `Reads.split` hit the default 200000
heartbeat limit at `whnf`. Separate runs distinguished the logical failure.
Clearing `long` before deriving `s ≠ q` retained `s < f` and
`len a s ≤ len a p`. The arc closed. Writing `u` for the four clone-row
puts, the sole remaining link goal was
`(put u (4 * q + 1) (f + 1)).getD (4 * s + 1) 0 = Array.getD a (4 * s + 1) 0`.
Clearing `lt` in advance left the original arc proof `d` mismatched against
`(put t (4 * p + 2 + b) v).getD (4 * s + 2 + b) 0 = Array.getD a (4 * s + 2 + b) 0`.

The focused positive source passed under the shared slot 1 lock with
the pinned WSL imports, one Lean thread and `lean -j2`, unchanged settings
and statements. Scratch `#print axioms` listed only `propext` and
`Quot.sound` for both Reads proofs, the unchanged `Scan.advance`,
`clone_lower` and `clone_top`. `prepared_old` additionally used
`Classical.choice`. No public Lean changes or shared builds during the probe.

## Authorized adoption

Applied the checked simplifications in `Reads.advance`, `Reads.split`,
`prepared_old`, `clone_lower` and `clone_top`. All signatures, guards,
capacity arguments and changed-cell cases remain intact. No library
automation or settings changed.

Rebuild in dependency order under `Examples/Language/SuffixAutomaton/Representation/`.

1. `Path.lean`
2. `Fields.lean`

The first full check stopped at the import of `Machine.Trace` because
the private `Examples` tree shadowed the public module. A private symlink
to the pinned `Machine` build directory restored the dependency. Both
complete modules passed without warnings under separate slot 1 locks
with `LEAN_NUM_THREADS=1` and `lean -j2`. The private `Fields` build used
the newly compiled private `Path.olean`. A third locked invocation imported
the resulting `Fields` and confirmed the same six axiom lists above.
Downstream `split_copy` and `split_old` each used only `propext`,
`Classical.choice` and `Quot.sound`. No shared outputs were written.

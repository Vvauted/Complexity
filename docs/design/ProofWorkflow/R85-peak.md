# R85 Bisection measurement

## First success

`Examples.Language.PeakCompiled` already proves `measured` for every limit and cursor once the constant 2, descriptor length and array cells fit. Import `Complexity.Computability.Ram.Compiler.Language.ArrayFunction.Input` and open `Ram.LanguageCompiler.ArrayFunction`. With the original `obs` and `bound`, this checked directly in scratch.

```lean
have width : 2 ≤ 1 + inputWordWidth a := Nat.add_le_add_left (inputWordWidth_pos a) 1
have fits := size_lt_word (xs := a) le_rfl
rw [obs.size_eq] at fits
have run := measured (limit := 0) (cursor := 0) (width.trans_lt Nat.lt_two_pow_self)
  obs bound fits (cell_lt_word le_rfl)
```

This witnesses `∃ w, Run w 0 0 xs h lo n (work toll n)` at `1 + inputWordWidth a`. It uses the original borrowed view, heap, interval and program. The word lemmas depend only on the array. No packed layout or new domain hypothesis is needed. Zero cursor and limit specialize the universally quantified measurement of this nonallocating body. They supply no physical launch.

## Paired proof boundary

Apply `FunctionWorkDepth.of_stmt`, introduce `args heap ⟨same, kept⟩` and substitute both entry equalities. The private probe passed the above `run` to an explicit section parameter converting an arbitrary `ArenaReturns` on this body and entry to `StmtWorkDepth` at its exact bound and depth. This checks both the inline proof and a version unpacking the width existential. An attempted application at `lo + 1` failed. The result retains `work toll n + 2` and `depth n`. Initialization is added once by `of_stmt`. The original `price`, `toll`, launch and independent child budget checks need no change.

The parameter was an extra premise of the initial scratch declaration only. This first stage made no public Lean edits.

## Actual width and controls

For any `w`, a snapshot `xs.Contents h #[2 ^ w]` precludes a `FunctionArenaLaunch` of the actual singleton query at width `w`. Reading cell zero via `launch.arena.heapRep.read` would give `2 ^ w < 2 ^ w`. Checked first for two bits and value four, then for arbitrary width. In the generic test `decide` on `0 < #[2 ^ w].size` rejected the free variable. `Nat.zero_lt_one` proves it definitionally. The existing `execute` must retain its launch-specific width, arguments, memory, cursor and depth evidence.

Private pinned WSL slot 1 with `LEAN_NUM_THREADS=1` and `lean -j2` passed without warnings. Scratch `#print axioms` for the existential measurement, parameterized paired proof and narrow-launch refusal reported only `propext`, `Classical.choice` and `Quot.sound`. This does not certify the pending general conversion.

## r85-rule migration

The final [PeakBudget proof](../../../Examples/Language/PeakBudget.lean) applies `FunctionWorkDepth.of_stmt`, substitutes both entry equalities and closes with `ArenaReturns.workDepth run` using the finite width above. The original `peak_bounds` signature is unchanged. There is no extra premise, recursive proof or adapter. The body measurement supplies `work toll n` and `depth n`. Function initialization still costs two. The original launch conditions and compiler-derived toll remain unchanged.

The independent `packaged` check introduces `second.property` then `first.property`. One `ram_source_calls +local using [peak_total a]` finds both child contracts at their actual intervals. The author still supplies interval arithmetic, `depth_half`, `work_half` and the local toll calculation. Both insufficient work and insufficient depth remain rejected. The original ordered application also passed separately in scratch. The published `no_launch_oversized_singleton` proves the width refusal for every `w` from the actual launch memory.

The first check with the published rule and the final copied Windows module both passed without warnings under the pinned slot 1 settings. Scratch `#print axioms` on `peak_bounds`, `packaged`, the ordered control, `no_launch_oversized_singleton` and `ArenaReturns.workDepth` reported only `propext`, `Classical.choice` and `Quot.sound`.

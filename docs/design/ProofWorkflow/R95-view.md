# R95 • Payload range at the actual launch

`HeapRep.read` proves a bound on the encoded value of one successful
read. `HeapRep.read_fits` packages one such value for a local.
`HeapRep.view_length_lt` handles the descriptor length, and `arena_read`
consumes a quantified range. I found no existing application taking just
the launch and contents to the quantified payload bound.

The new `Complexity.Computability.Ram.Compiler.Language.Arena.LaunchContents`
imports only `Arena.FunctionExecution`. In `Ram.LanguageCompiler` the
checked application is

```lean
mkAppM ``FunctionArenaLaunch.contents_lt_wordBound #[launch, observed]
```

For `observed : xs.Contents heap a` at the launch heap, this gives
`∀ i (hi : i < a.size), cellToNat a[i] < 2 ^ w`. For Nat, the result
is definitionally the exact range in `PeakCompiled.execute`. This saves
constructing the two binders, projecting the arena memory, composing
`observed.read hi` with its physical read and extracting the final conjunct
at each use. The theorem does that once with existing proofs. No view
length, search interval, depth, arithmetic headroom or totality follows.

In isolated WSL slot 2 the original scratch check and the copied Windows
module passed. A separate elaborator applied the two arguments, checked
that no expression holes remained and matched the resulting type to
both Nat and Boolean targets. Guarded controls rejected a stale heap,
an unrelated array, an explicitly mismatched buffer and direct use at a
different width. A second view genuinely observing the same array on
this heap suffices for the array bound. The observation need not be an
argument of the launched function.

`#print axioms` for the new theorem and both application proofs reported
only `propext`, `Classical.choice` and `Quot.sound`. No shared build,
consumer or launch definition changed.

## Peak launch integration

With the first published `ExecuteTactic`, the real `execute` target and
`ram_execute launch using (measured (a := a)), peak_total a` reported
an unknown anonymous metavariable and `Lean.Expr.mvarId! … mvar expected`.
Wrong-width and wrong-cursor measurements failed at entry matching as
expected. The positive case, stale observation, missing interval bound
and short depth reached the panic. Those failures cannot count as
refusal checks.

I isolated the lifted Boolean test on a concrete expression. Lean ran
the monadic inspection in `depth.isMVar && !(← checkedDepth depth)`
even when the first condition was false. Peak fixes the measurement's
depth to `depth n`. I reported the unconditional inspection and suggested
nesting it under the metavariable check. No driver edits or client
workaround.

### Corrected driver

The same proof passed after the coordinator fixed the concrete-depth
guard. The only changes in `Examples/Language/PeakCompiled.lean` were
the `Arena.Measured.ExecuteTactic` import and the proof of `execute`.

```lean
ram_execute launch using (measured (a := a)), peak_total a
```

The driver obtained the word and length bounds from the launch, the
payload range from the observed view at that heap, and the source input
from the original contents and interval bound. No additional local
adapter was needed. The author still supplies the mathematical array,
`obs`, `bound`, the actual launch, and independent measurement and total
correctness proofs. The theorem keeps `depth n`, the same arguments and
heap, the returned maximum, unchanged cursor and the original `price n`
including initialization, call overhead and halt.

Five unguarded private variants now failed without a panic. Dropping
`bound` left `lo + n ≤ a.size`. Moving the observation to another heap
left `xs.Contents h a`. Fixing the measurement at `cursor + 1` or
`w + 1` failed at entry matching. A two-element interval launched with
zero depth left `depth 2 ≤ 0`. These controls stayed in scratch.

Slot 2 checked the full copied Windows file against the updated public
imports, and `cmp` confirmed identity. The separate scratch audit for
`execute` and `measured` reported only `propext`, `Classical.choice` and
`Quot.sound`. No shared builds or changes to the driver.

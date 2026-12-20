# R86 · A measured suffix automaton extension

## Candidate and boundary

Use [Execution](../../../Examples/Language/SuffixAutomaton/Execution.lean)
and the existing `(corePrice i r).property`. The inner `measured` theorem
starts at the loop after two local bindings. The property measures the
complete source body, including those bindings. The intended R85 target is

```lean
StmtWorkDepth SAM.program SAM.extendBody
  ⟨SAM.extend_args xs last f b, h⟩ (corePrice i r).val 0
```

Here `i` counts installed edges and `r` counts redirected edges in the
supplied extension. The body initializes a row and follows suffix links.
The split branch reads the old link and both edges before writing a clone,
changes two links, then redirects edges. The heap can change even though
the cursor is preserved. No new traversal or heap witness is required.

Keep the published invocation price
`Ram.LocalCompiler.Function.callSteps (programControl SAM.program)
(lowerFunc SAM.program SAM.extendId) ((corePrice i r).val + 2) + 1`.
The conditional statement goal uses only the core component. The existing
`execute` still needs its width, depth-zero `FunctionArenaLaunch` and
`ArenaRep placement cursor cursor h start`. The sequence variant
`Bridge.runExtension` uses its own capacity, `H ≤ limit` and arena at
`H`. Neither launch follows from a conditional budget.

## First obligations and ordinary Lean

The property takes `ext : Extension a last f b out next i r`, then
`obs : xs.Contents h a`, then `4 * xs.length + 4 < 2 ^ w`. The extension
already contains binary input, old-state ordering, two spare rows,
bounded payloads, growth and the actual walk. The entry alone does not
determine the mathematical tables or the returned identifier. Keep the
extension as evidence and require the observation at the same heap.

Before the projection is available, the following measurement was checked
for arbitrary `limit` and `cursor`. A single elaborated term infers the
local width without naming it.

```lean
example (ext : Extension a last f b out next i r) (obs : xs.Contents h a) :
    ∃ w, ArenaReturns SAM.program w limit 0 SAM.extendBody
      ⟨SAM.extend_args xs last f b, h⟩ cursor cursor (corePrice i r).val := by
  exact ⟨_, (corePrice i r).property ext obs Nat.lt_two_pow_self⟩
```

With witness `4 * xs.length + 4`, `apply (corePrice i r).property` and
`all_goals assumption` solved both data premises. The sole failure was

```lean
⊢ 4 * xs.length + 4 < 2 ^ (4 * xs.length + 4)
```

An earlier split `refine ⟨_, ?_⟩` failed immediately with
`don't know how to synthesize placeholder for argument 'w'` and goal
`⊢ ℕ`. Keeping the proof term together resolves that dependency.
For this client a direct application of the bridge to the term above
should suffice. Test `ram_from_measurement using (corePrice i r).property`
against it once available. No special solver for tables is justified.
The bridge and tactic themselves remain untested in this phase.

## Width controls and validation

Use `Bridge.firstExtension (n := 1) (by decide) c` for either input bit,
with `obs : xs.Contents h (zeroTable 1)`. The observation gives length 16.
For the actual resulting extension the body measurement checks at seven
bits. For six bits the fixed-width application fails at `decide` on
`4 * 16 + 4 < 2 ^ 6`, which Lean proves false. This refutes the sufficient
guard. It does not prove that the machine must overflow at six bits.

At four bits the entry itself fails. The scratch theorem proves
`¬ EnvFits 4 (SAM.extend_args xs 1 2 c.toNat)` because `fit .here` would
give `16 < 16`. An initial `fit _ .here` supplied an extra argument
because the type is implicit. A separate guard rejects applying the same
measurement with the old observation to an arbitrary different heap.

Private WSL slot 2 checked `Extension.lean` against pinned
`Examples.Language.SuffixAutomaton.Sequence` and
`Complexity.Computability.Ram.Compiler.Language.WorkDepth` with the
exclusive lock, `LEAN_NUM_THREADS=1` and `lean -j2`. The final positive
file and its refusal guards passed with default settings. Scratch
`#print axioms` for `localMeasurement`, `narrow` and `corePrice` reported
only `propext`, `Classical.choice` and `Quot.sound`. No private adapter
or public proof change was needed.

## R85 bridge check

The pinned `Arena.Measured.WorkDepth` import now supplies the projection.
The private guide draft proves the exact statement target above with

```lean
exact ArenaReturns.workDepth
  ((corePrice i r).property (limit := 0) (cursor := 0) ext obs Nat.lt_two_pow_self)
```

Both arena coordinates are universally quantified in this measurement.
The local witness does not supply a physical arena for the caller.
The bound mentions only the original counters and compiler price.
No new assumptions, adapters or changes to the algorithm were needed.

Two guarded applications failed as required. The original contents
observation cannot support a target at an arbitrary other heap. An
extension on another input table cannot use the same observation without
a relation between those tables. Both checks concern applications of the
given evidence, not impossibility of another proof at the new entry.
The seven, six and four bit checks also passed in this draft.

The isolated slot 2 check of `Extension.lean` on the pinned WSL modules
passed without warnings at the original settings. Scratch `#print axioms`
for `explicitBound`, `narrow` and `ArenaReturns.workDepth` each gave
`propext`, `Classical.choice` and `Quot.sound`. The public guide awaits
the tactic check, including refusal of an unspecified extension.

## R86 projection and guide

[FromMeasurement](../../ComplexityDocs/Verification/FromMeasurement.lean)
keeps the explicit projection alongside the checked tactic application

```lean
ram_from_measurement using ((corePrice i r).property ext)
```

This closes both `extensionBound` and `functionBound`. The latter uses
`args = SAM.extend_args xs last f b ∧ heap = h`, exactly the body price
plus two initialization instructions, and depth zero. Both applications
find `obs` at the actual heap. The user supplies the extension, including
the mathematical walk and counter indices. No second traversal or helper
is hidden in the guide. The explicit application was already short here.
The tactic removes the local width and arena choices and handles the exact
function entry. Launch conditions and the published invocation price
remain unchanged.

The first scratch file ran each refusal unguarded. Lean reported
`supply the missing measurement data explicitly` with goal `Table` when
given only `(corePrice i r).property`. The other three diagnostics were
`could not establish this part of the measurement premise` with the
following obligations.

* Changing just the entry heap required `xs.Contents other a`.
* Observing the output table instead of the input required `xs.Contents h a`.
* Fixing the first extension to six bits required
  `4 * xs.length + 4 < 2 ^ 6`.

These were premise failures with no heartbeat errors. The guide guards
each and proves the same first extension bound through the tactic at
seven bits. It also proves the negated six-bit guard and the separate
four-bit failure of the actual input encoding. There is no claim that
seven bits suffice for code, stack or placement.

The final guide source passed without warnings in private slot 2 with
the pinned r86-projection modules, the exclusive lock,
`LEAN_NUM_THREADS=1` and `lean -j2 Extension.lean`. Scratch-only
`#print axioms` for `explicitBound`, `extensionBound`, `functionBound`,
`narrow` and `ArenaReturns.workDepth` each reported only `propext`,
`Classical.choice` and `Quot.sound`.

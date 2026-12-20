# R80 checkCell from initial contents

## Reproduction on the pinned API

The private copy keeps the complete `Entries` program from
`docs/ComplexityDocs/Verification/IntermediateCalls.lean` unchanged.
Fix an ordinary array `a` and use this same predicate throughout.

```lean
private def ready (xs : Buffer .nat) (i _v : Nat) (h : Heap) : Prop :=
  xs.Contents h a ∧ i < a.size
```

There is no heap after entry, future equation, payload restriction,
price or call result in the domain. The input `v` can differ from
`i + 1`. The program returns the index from `put`, increments a copy
of that index, stores it at the returned index, and calls `fetch`.

Prove both helper contracts from their bodies. The writer has domain
`ready a` and returns

```lean
fun xs i v h j f => j = i ∧ h.write xs i v = .ok f ∧
  xs.Contents f (a.setIfInBounds i v)
```

`source_path +access` constructs the store. The only array conversion
in the proof is `rw [Array.setIfInBounds_def, dif_pos bound]`. The
reader is generic in the offset and needs the exact observation
`h.read xs i = .ok (i + offset)` at its entry. It returns that value
and the same heap. This makes a stale payload observable, without
naming an external final heap. Both caller proofs use these same
two total contracts with offset one.

The unbudgeted caller proves

```lean
fun xs i v h n f => n = i + 1 ∧
  ∃ mid, h.write xs i v = .ok mid ∧ mid.write xs i (i + 1) = .ok f
```

The first plain attempt at `source_path +access calls [putTotal a,
fetchTotal 1]` found the first returned heap and updated contents.
It stopped at `Stmt.write` with the concrete missing bound
`args.tail.head < (a.setIfInBounds args.tail.head args.tail.tail.head).size`.
The original range was on `a.size`. One local
`have range := bound.trans_eq seen.size_eq` supplied the corresponding
view-length bound. With that fact the path passed, including the
second call. The postcondition uses reflexivity and the two actual
equations in context. No heap was selected by the caller beforehand.

## Paired derivation

With `writer` and `reader` the unchanged uniform helper budgets, both
`function_budget%` on the new domain and the two-pair
`ram_source_calls` attempt stopped with `missing successful observation`
at the store between calls. The pinned `CallPrefix.reach` invokes
`SourceAccess.step` for `StmtWorkDepth.seq_write` with direct evidence
only. Even a complete snapshot in the writer postcondition does not
supply this second execution equation.

The following private proof passed. The existential choice introduced
by `heap_write` occurs inside the actual writer continuation.

```lean
private theorem paired : FunctionWorkDepth Entries.program Entries.checkCellId
    (Entries.checkCell_onArgs (ready a)) (fun _ _ => 167) (fun _ _ => 1) := by
  ram_source_calls_intro
  rename_i xs i v h input
  have range := input.2.trans_eq input.1.size_eq
  apply StmtWorkDepth.mono
  apply StmtWorkDepth.call_of_spec writer.property (putTotal a)
  all_goals try ram_call_input
  case body =>
    rintro j mid ⟨same, first, afterPut⟩
    change j = i at same
    subst j
    change Buffer.Contents xs mid (a.setIfInBounds i v) at afterPut
    heap_write mid.write xs i (i + 1) as finish second done
    ram_source_calls using [(reader.property, fetchTotal 1)]
    all_goals exact Nat.le_refl _
  all_goals exact Nat.le_refl _
```

The two `change` steps display the argument projections as the user
index and buffer. The caller extracts the writer result equality,
substitutes the returned index and gives the actual intermediate heap,
buffer, address and computed payload to `heap_write`. The ordinary
resource driver then follows the local copy, assignment and charged
store, derives the read at the returned heap, and checks the reader.
No inlining of either helper body occurs in this proof.

For inference the same tactic body also passed inside
`⟨_, _, by …⟩ : FunctionBudgetOn Entries.program Entries.checkCellId
(Entries.checkCell_onArgs (ready a))`. Both `work = 167` and
`depth = 1` checked by `rfl`. This is actual inference with two holes
before the arguments. The local heap does not occur in either price.
The existing wrapper contributes two to body work 165, and the two
calls reuse one level.

## What to share

For a reached paired store, first try the explicit equation. If that
is absent, extract the fully determined write after the local
assignment, recover contents on the returned heap and apply the same
bound and store procedure as the source path. Use the resulting
equation with the ordinary charged `seq_write` rule. Retain the new
snapshot for the next call. A size rule for `Array.setIfInBounds`
would address the separate source bound issue. No knowledge of the
index increment belongs in either driver. It already occurs in the
program. The caller still needs the writer's index equality and the
reader's actual input observation.

## Checks

The clean private file passed using the public pinned modules, exclusive
WSL slot 1, `LEAN_NUM_THREADS=1` and `lean -j2`. Scratch
`#print axioms` for `putTotal`, `checkTotal`, `paired` and `inferred`
reported `propext`, `Classical.choice` and `Quot.sound`. The reader
`fetchTotal` used only `propext` and `Quot.sound`.

## Resolution on r80-lengths

The original `FunctionTotal.of_wp` entry with
`rintro args h ⟨seen, bound⟩` now passes unchanged. The very next
line is `source_path +access calls [putTotal a, fetchTotal 1]`.
It constructs the write on the heap returned by `put` and establishes
the reader's exact input. No extra length fact, coordinate conversion,
intermediate `heap_write` or supplied future heap occurs in the caller.
Only the witness and the two successful equations remain after the
returned value is identified. The conversion to `setIfInBounds` in
the writer's own result proof remains ordinary array mathematics.

Published `docs/ComplexityDocs/Verification/CurrentCalls.lean` imports
the existing IntermediateCalls module and uses its `Entries` program.
Both budget routes use the same two helper contracts as the source
proof. Work 167 and depth 1 still reduce by reflexivity. All seven
refusal checks listed above passed with the successful source theorem
present. In scratch `#print axioms` for `checkTotal`, `putTotal`,
`paired` and `budget` reported `propext`, `Classical.choice` and
`Quot.sound`. The reader used `propext` and `Quot.sound`.

In the independent `TraversalSteps.process_total` proof the only edit
moves `have hi := active.trans_le fits` below both refusal checks and
the successful source path. The path now handles the clear using the
original `i < stop` and `stop ≤ xs.length`. Removing separation or
the active comparison still blocks the respective proof. The later
`setIfInBounds` argument uses `hi` to exclude the out-of-bounds case.
The complete scratch module passed, including its resource checks.
`#print axioms process_total` and `#print axioms processBudget`
reported only `propext`, `Classical.choice` and `Quot.sound`.

Final copies of both Windows files were compared byte for byte and
compiled separately without diagnostics in private WSL slot 1 under
the shared exclusive lock. The TraversalSteps diff contains only the
move of `hi`. No entry point, manual index, or earlier guide was edited.

The direct failed budget attempts are diagnostic only. The refusal
checks for 166 work at depth 1 and for 167 work at depth 0 each used
the same manual bridge as the successful paired derivation with only
the tested allowance reduced. Both `#check_failure` checks passed.
These checks concern the compiler's structural derivation, not a
semantic lower bound. The first control harness produced linter
warnings on unreachable tactics in negative branches and unused
bindings inside the deliberately rejected derivations.

## Public r80-effects

A fresh scratch module imports `ComplexityDocs.Verification.IntermediateCalls`
and opens its namespace. It reuses the actual `Entries` declarations.
With the original `ready a` above, both the direct and inferred
resource proofs now work with the ordinary pairs in order.

```lean
private def budget := function_budget% Entries.program Entries.checkCellId on
  (Entries.checkCell_onArgs (ready a))
  using [(writer.property, putTotal a), (reader.property, fetchTotal 1)]
```

There is no opening of a continuation, projection change, intermediate
store, extra size proof or future heap in the resource proof. The
previous manual negative test expecting an unrelated old write to
block progress is obsolete. On the updated API the driver can still
construct the actual required store from the real current snapshot.
Use a missing current snapshot or wrong reader requirement to test
refusal instead.

### Source blocker

With `FunctionTotal.of_wp` and `rintro args h ⟨seen, bound⟩` the first
blocked statement in `source_path +access calls [putTotal a, fetchTotal 1]`
is the store after the first call. Keeping the input bundled did not
fix it. A private diagnostic used the named argument introduction
from Arena.Measured.Return and exposed both original facts by
definitional equality. The exact context at the stop includes

```lean
seen : Buffer.Contents xs h a
bound : i < a.size
finalHeap✝ : Heap
observed✝¹ : h.write xs i v = Except.ok finalHeap✝
observed✝ : Buffer.Contents xs finalHeap✝ (a.setIfInBounds i v)
```

The trace reported `stopped at @Stmt.write: missing index bound for the current access`
with goal `i < (a.setIfInBounds i v).size`. This still occurs with no
entry projections in either fact. The failed source theorem is
excluded from successful axiom checks. The earlier length conversion
remains diagnostic only.

### Isolated resource validation

A separate clean slot 1 scratch file with the same two helper contracts
and no failed caller theorem passed with no warnings. Both budget fields
checked by reflexivity. The direct `ram_source_calls` proof also passed
at 167/1. The following independent `#check_failure` cases all passed.

- Remove the original bound or the original contents.
- Keep the index and correct first write equation but omit the current
  contents from the writer postcondition. The old array is insufficient.
- Keep the first equation and updated contents but omit the returned
  index equality.
- Require the reader to see the index plus two.
- Give the identical direct proof 166/1 or 167/0.

The clean file's axiom reports for `paired`, `budget` and `putTotal`
contained only `propext`, `Classical.choice` and `Quot.sound`.
`fetchTotal` used only `propext` and `Quot.sound`.

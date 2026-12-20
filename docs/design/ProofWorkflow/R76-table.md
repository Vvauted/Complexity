# R76 source contracts across a table read

## Initial probe

With the published r76-call modules, the original `cascadeTotal` statement,
`apply FunctionTotal.of_wp`, `intro args heap input` and
`source_path +reads calls [scanTotal a b key len, scanTotal c d key m] via Cascade.imports.Wrapper.embedding`
left two goals. The first was `body.hpre` for
`cast … (Wrapper.scan_onArgs (ready a b key len)) (Args.eval …) heap`.
The continuation was `TotalWP Cascade.program (Stmt.read … (Stmt.call …)) …`.
The first returned value and heap had already been replaced by
`run b key (run a key len)` and `heap`. The initial hypothesis still had
type `Cascade.scanNext_onArgs (cascadeReady a b table c d key len m) args heap`.
The next probe exposes just its conjunction, as in the paired budget macro.

## Initial integration on r76-call

`change _ ∧ _ at input` discharged the imported first input but left
the same read. The successful proof introduces the four leaves of
`cascadeReady` directly. This makes both the table contents and its
optional lookup available to the access solver.

```lean
apply FunctionTotal.of_wp
rintro _ _ ⟨_, _, _, _⟩
source_path +reads calls [scanTotal a b key len, scanTotal c d key m]
  via Cascade.imports.Wrapper.embedding
exact ⟨rfl, rfl⟩
```

The final conjunction is the original result equation and preservation
of the entry heap. Both follow by conversion after the second call. No
argument projections, point read, heap substitution or private helper
remain in the source proof. The author still supplies the first and
second readiness predicates, the actual table observation and the
lookup at the first result. The same ordered source contracts and
embedding occur in `cascadeBudget`. No work, depth or word premise
enters `cascadeTotal`.

## Controls and validation on r76-call

The full module retained the public wrong-address budget rejection
and the exact work and depth theorem. A scratch copy of the source
proof checked that clearing the selected lookup or the second
readiness proof independently prevented full closure. A redundant
`done` in the first scratch control triggered an unreachable-tactic
warning because the preceding proof step already failed.

The pinned WSL slot 2 check passed with the original settings and
the Windows module matched the checked prefix byte for byte.
`#print axioms` reported only `propext`, `Classical.choice` and
`Quot.sound` for `WorkDepth.cascadeTotal`, `WorkDepth.cascadeBudget`,
`WorkDepth.cascadeBounds` and the scratch control theorem.

## Final integration on r76-coordinates

The full module passed with the initial input intact. The public proof
now uses the following body.

```lean
apply FunctionTotal.of_wp
intro args heap input
source_path +reads calls [scanTotal a b key len, scanTotal c d key m]
  via Cascade.imports.Wrapper.embedding
exact ⟨rfl, rfl⟩
```

Both imported preconditions and the table read closed from the original
`Cascade.scanNext_onArgs` hypothesis. No `change`, conjunction split or
explicit hint was needed. Only the result and heap equations remained.
The earlier failure and manual unpacking apply to r76-call.

The isolated slot 2 run of `Coordinates.lean` passed without warnings,
including the unchanged public wrong-address rejection. The three
axiom queries for `cascadeTotal`, `cascadeBudget` and `cascadeBounds`
again reported only `propext`, `Classical.choice` and `Quot.sound`.
The two separate scratch source refusal checks above belong to r76-call.

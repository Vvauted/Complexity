# R73 Resume a blocked read after a local rewrite

The existing `SourcePath.lean` example now tests a nested proof after
the first store. The initial pass reaches `checkSample` on `finish`.
The old observations refer to `initial`, so an immediate retry must fail.
The following steps run before any change to the parent goal.

```lean
source_path
fail_if_success source_path
have loaded : finish.read xs 0 = .ok sample := by
  rw [Heap.read_write written]
```

The rewrite closed the local equality. Moving the existing `change`
after the nested proof checks that the parent is still the reached
`TotalWP` with the original buffer and the actual heap `finish`.
Plain `source_path` then uses `loaded` and `small`. The final
`⟨rfl, rfl⟩` checks the sample and heap. The normal postcondition is
false, so this path must return before the flag store. No assumption
about cell one or auxiliary proof adapter was added.

The wrong payload, absent comparison, earlier observations and missing
current read guards all passed. The full guide passed in private WSL
scratch against r73-resume under the slot 2 exclusive lock with
`LEAN_NUM_THREADS=1` and `lean -j2`, exit 0. For `#print axioms` only,
the anonymous example was named `resume` in scratch. Both `returnSample`
and `resume` reported only `propext`, `Classical.choice` and `Quot.sound`.
The Windows file matched after restoring the anonymous declaration,
removing the axiom commands and normalizing line endings.

# R86 project the range update measurement

## Consumer

The first whole-function attempt passed against the pinned
`Arena.Measured.FromMeasurement` import. The proof uses the exact
domain and the original theorem statement.

```lean
theorem Visit.paired (run : Visit t B ql qr cap p lo hi h s f n d) :
    visitBound t p lo hi ql qr cap h (toll * n + 2) (d + 1) := by
  ram_from_measurement using run.measured
```

The author supplies the actual visit. It fixes the views, data bound,
path, initial heap, endpoints and indices. The tactic opens the exact
argument and heap predicate and charges the two initialization steps
once. The measured body has work `toll * n` and depth `d + 1`. There
were no residual goals, preliminary rewrites, explicit witness choices
or private helpers. The tactic covers the four descriptor lengths and
the scalar bounds from the measured rule. The free width, limit and
cursor are local to the measurement proof. Actual execution still
requires the original launch and word evidence in `Visit.executeAt`.

## Checks

The isolated WSL slot 2 run used the exclusive lock, `LEAN_NUM_THREADS=1`
and `lean -j2` with unchanged limits. The full file passed without
warnings. Scratch `#check Visit.paired` confirmed the exact entry
and both bounds above. Scratch `#print axioms` on `Visit.paired`,
`splitBudget` and `pullBudget` reported only `propext`,
`Classical.choice` and `Quot.sound`.

A separate scratch run called the tactic directly on five deliberately
invalid statement goals. The first four reported
`measurement does not match the statement, entry, work or depth`
and printed both the supplied and requested judgments. Each changed
just one field of a measured `Run`.

| Field | Measured | Requested |
| --- | --- | --- |
| Heap | `h` | `k` |
| Root argument | `p` | `p + 1` |
| Depth | `d + 1` | `d` |
| Core work | `work` | `work - 1` |

With `run.measured (w := w) fit two width fp flo fhi fql fqr` at a
fixed width the tactic reported `could not establish this part of the
measurement premise` with exactly `cap < 2 ^ w`. It did not choose a
different width. No refusal depended on a timeout.

Only the import and proof body changed in the public module. The
published text matched the checked copy after omitting the scratch
inspection commands and normalizing line endings. The independent
six-call split budget, ordered and local controls, measured proof,
compiler charges and launch conditions are unchanged.

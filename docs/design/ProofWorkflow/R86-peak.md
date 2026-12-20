# R86 Bisection projection

Pinned `r86-projection` accepted `ram_from_measurement using (measured (a := a))` directly on the original `peak_bounds` and separately on the underlying statement at the same entry. Both proofs checked with only `propext`, `Classical.choice` and `Quot.sound`.

The optional bare `ram_from_measurement using measured` probe produced the expected data diagnostic

```text
supply the missing measurement data explicitly
  Array ℕ
```

The argument environment identifies the view, offset and length. The author selects the mathematical array and proves the current contents and interval bound. No heartbeat limit was reached.

## Migration and checks

[PeakBudget](../../../Examples/Language/PeakBudget.lean) imports `Arena.Measured.FromMeasurement` and no longer imports `ArrayFunction.Input` or opens its namespace. The complete proof is the single tactic application above. The tactic handles the exact entry, finite cell family, width, cursor, limit and return-flag initialization. The stated work remains `work toll n + 2` and the depth remains `depth n`. No change to launch requirements, the narrow-launch theorem or the independent packaged child checks.

The Windows file copied to private slot 1 passed under pinned WSL with `LEAN_NUM_THREADS=1` and `lean -j2`. Scratch `#guard_msgs` checked the precise bare-rule diagnostic. The statement probe rejected missing contents, missing interval evidence, fixed width one and a shifted offset, then succeeded with the original inputs. The original insufficient-work and insufficient-depth checks remain in `packaged`. No warnings. Scratch `#print axioms` for `peak_bounds`, `packaged`, `no_launch_oversized_singleton` and the statement probe reported only `propext`, `Classical.choice` and `Quot.sound`.

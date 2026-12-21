# R113 · Launch a certified range update

[`Visit.executeAt`](../../../Examples/Language/SegmentBeats/Execution.lean)
passes `run.certified` directly to `ram_execute`. The caller no longer
opens `launch.arguments`, constructs `Fits`, specializes the visit at
the cursor and limit, or separates the exact call from its measurement.
The caller still supplies `d ≤ height` and `B ≤ 2^w`. The result, heap,
cursor, charge and address bound refer to the same execution.

The control fixes launch depth at `d+1`, so no depth adjustment is needed.
It clears only the arithmetic bound `B ≤ 2^w` and requires the launch tactic to fail.
With that proof available the identical tactic must produce all four
facts. The launch's argument ranges alone cannot justify the chosen
bound on intermediate products.

The WSL build checked both calls and the downstream `Initial.run` proof.

# R50 recursive array input

## Scope and author work

Keep the recursive algorithm, its statements and its existing induction.
Use the public call-input pass on the remaining premise of the matching
branch. The coordinator owns all shared builds.

The goal combines `i.succ - 1 = i`, contents of the same buffer at the
current heap and `i.succ - 1 ≤ values.size`. The author previously rebuilt
a tuple from reflexivity, the contents observation and a weakening of
the strict index bound. The new proof uses `ram_call_input` without a
private helper. The induction, successful read, guard, size information,
contents, recurrence arithmetic and work and depth definitions remain.

## Validation

The exact consumer passed locked WSL `lean -j2` in isolated scratch.
`#print axioms WorkDepth.bounds` reported only `propext`,
`Classical.choice` and `Quot.sound`. The initial missing-size control
tried to clear a bound still used by the read and guard. The resulting
unreachable tactic warning invalidated that control.
The corrected scratch pass cleared the dependent read and guard before
removing both size facts. A separate control removed the read and
contents. Both `fail_if_success ram_call_input` checks passed without
warnings and the unchanged full context closed the recursive premise.

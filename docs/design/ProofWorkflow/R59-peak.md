# R59 measured bisection calls

## Design and result

In `PeakCompiled.layer` the two calls have the same function index but
different intervals and symbolic prices. The left child covers the first
`n / 2` elements at `lo` for price `x`. The right child starts at
`lo + n / 2` and covers `n - n / 2` elements for price `y`. Its measured
proof expects the original heap. The left child's `peak_total a` proves
the heap equality needed to resume there. A shared buffer descriptor
alone would not establish this.

The first direct probe passed with two ordinary calls.

```lean
arena_call using first, (peak_total a)
arena_call using second, (peak_total a)
```

The public rule carries the result, heap, postcondition and range through
resumption. The author no longer introduces those binders, projects the
first equality, substitutes the intermediate heap or restarts the terminal
comparison manually. No adapter or `+guards` is needed. The entry split
and singleton read still use the original proof. The author supplies
the array observation and size relation, interval arithmetic, both
child proofs and `depth_half two`. The outer induction still proves both
strict decreases with `half_lt` and `sub_half_lt`.

The two calls retain their measured bodies and the same source totality
contract. Sequential nesting reuses capacity. The original `layer_le`
proof still accounts for both child prices and the local toll, including
call overheads. The work recurrence, launch price, cursor, width and
depth premises and machine execution statement are unchanged.

## Validation and controls

In isolated WSL scratch with the shared pinned path, `LEAN_NUM_THREADS=1`
and exclusive slot 2 lock `$HOME/.complexity-loop-second.lock`, the
complete migrated `lean -j2 PeakCompiled.lean` exited 0 without warnings.
Scratch `#print axioms` for `layer`, `layer_le`, `measured` and `execute`
each reported `[propext, Classical.choice, Quot.sound]`.

Separate scratch checks used `fail_if_success` in the actual recursive
branch. Offering the right certificate first failed, as did reusing the
left certificate at the second call. After the first call, clearing the
right proof and the paired child premise prevented `arena_return_step`
from finishing. Clearing the depth allowance prevented the two calls
from running consecutively. These checks require the supplied proof of
capacity even though the mathematical inequality is derivable.

For an independent heap check, generalize `h` to a fresh heap only in
`second`. With the connecting equality cleared, invoking the second
call could not close the proof. Substituting back with that equality
allowed the ordinary second call to finish. The first control draft
had unreachable instructions after rejected calls. The final controls
removed those instructions, performed heap generalization outside the
failure check and passed without diagnostics. No control code or axiom
queries are present in the public module.

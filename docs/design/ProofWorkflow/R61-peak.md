# R61 measured singleton read in Peak

## Design and scope

Use the existing bisection program with its symbolic layer price,
logarithmic nesting, cursor, input contents and pointwise word bounds.
At the singleton branch the author proves `hi : lo < a.size` from the
branch and interval evidence. Check whether the return pass can use
`obs.read hi` alone to follow the read and return, preserving the two
R59 `arena_call` invocations and the launch proof.

## What worked

Changing only the final read step failed with
`arena_return_step expects ArenaReturns with a price to infer`.
The original opening step leaves an `ArenaMeasured` goal with an
existential returned value, final cursor equality and step bound.
Starting in read mode preserves the `ArenaReturns` boundary while
the branch proof establishes the correct index.

```lean
arena_return_step +reads
· have hi : lo < a.size := by omega
  arena_return_step +reads using [obs.read hi]
```

Supplying both `obs.read hi` and `small lo hi` worked first. The displayed
version worked with the observation alone. The local `fits` supplies the
view length and the matching contents with `small` yield the selected
value's width for the read and return. The direct `ArenaReturns.read`
proof is still a viable alternative. The optional pass avoids manually
applying the range family twice and constructing the measured return.
It needs no private helper. The layer still takes `2 < 2 ^ w` and the
runner supplies `launch.two_lt_wordBound`. The interval bound, size,
subcall depth, source contracts, launch representation and numerical
work argument are unchanged.

## Controls

- A valid read at zero plus its own range left the `Stmt.read` goal
  open at arbitrary `lo`. Giving that candidate first and the correct
  one second closed the layer.
- With `small` removed, a bound at width `w + 1` left two obligations
  `a[lo] < 2 ^ w`, one at the access and one at the return.
- Clearing `fits` prevented closure despite the matching access and
  pointwise range family.
- The first zero-budget probe left the larger price of `ArenaReturns.mono`
  undetermined. Its warning about an unreachable tactic invalidated that
  test. Fixing both prices explicitly to zero in a separate scratch
  attempt showed the actual read before and after the pass. It stayed
  open despite the correct observation. This checks rejection by the
  rule and does not establish a lower bound theorem.

## Validation

The complete minimal-hint scratch module passed on the pinned public
R61 API. Scratch `#print axioms` on `layer`, `measured` and `execute`
reported only `propext`, `Classical.choice` and `Quot.sound`. Failed
diagnostic runs were excluded from that audit. All invocations used
isolated WSL scratch `agents/r61-peak`, exclusive slot 1,
`LEAN_NUM_THREADS=1` and `lean -j2`.

After confirmation of R59 commit `bb3caca`, only the two return steps
changed in the Windows file. The final source matched the successful
probe without its audit commands. A fresh byte-identical copy of the
Windows file passed Lean with no warnings. The scoped diff check reported
only Git's working-tree line-ending notice. No shared build was run.

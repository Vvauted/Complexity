# Fixed stopping cost and a rate per matching cell

Use the recursive `Trailing.count` from `Examples/Language/WorkDepth.lean`.
The work function is

```lean
fun _ _ => 31 + run values key len * (callCost program countId 0 + 36)
```

The stopping comparison costs at most 29 and function initialization
adds 2. The per-hit charge and the depth `run values key len` are unchanged.
This regrouping preserves the prior allowance at every input. It ends
in multiplication even when the number of hits is unknown.

Keep the actual `input` domain and induction on `run.induct_unfolding`.
The view's contents and the prefix bound justify the last read.
The indexed guard determines whether the call occurs. Only a hit
supplies a recursive contract. The desired interface opens the same
`ram_source_bounds_intro (xs target n)` in all three cases and lets
`ram_source_bounds +local` select that contract before comparing work
including the wrapper and depth independently.

## Existing interface in isolated WSL slot 1

Before induction, `ram_source_bounds_intro (xs target n)` failed at
`apply FunctionWorkDepth.of_stmt`. The conclusion expected
`fun args heap => ?work args heap + 2` while the target still had the
product above. No branch or call obligation had been opened.

In scratch a private `regroup` lemma converted a contract over the same
input with work `core hits + 2` and depth `hits` to work
`31 + hits * (callCost program countId 0 + 36)` at that depth.
It used `FunctionWorkDepth.mono_bound`, `unfold core` and `omega` for work,
then reflexivity for capacity. Applying it **after induction** in each
branch left the recursive hypothesis in the new product form.
The existing intro and unchanged branch proofs including
`ram_source_bounds +local simp [core]` then passed. This was a fresh
proof from the same program, without invoking the prior bounds theorem.
`#print axioms WorkDepth.bounds` reported only `propext`,
`Classical.choice` and `Quot.sound`.

Three unguarded variants kept the old entry shape to isolate failures
after introduction. Clearing the recursive hypothesis on a hit gave
`no resource contract for call to countId in program`. Reducing the
stopping allowance from 29 to 28 left the mismatch branch's
`budget` comparison open. Setting depth to zero left
`max (0 + 1) 0 ≤ 0` in `capacity`. All ran with the shared lock,
pinned imports and unchanged limits. The pending test removes
`regroup` and the auxiliary `core` unfolding entirely.

## Direct entry proof on the R92 structural build

The product form passed with no conversion, unfolding hints or local
arithmetic. The empty branch uses `ram_source_bounds`. The two read
branches still convert the indexed guard using the actual prefix bound,
then use `ram_source_bounds +local`. The recursive hypothesis now carries
the product expression directly. No call-chain interface was involved.

The three unguarded controls used the new entry form too. Clearing the
hypothesis on a hit reported `no resource contract for call to countId in program`.
Replacing 31 by 30 left the mismatch branch's `budget` open. Keeping
31 but demanding zero depth left `max (0 + 1) 0 ≤ 0` in `capacity`.
No heartbeat failures occurred.

The checked guide retains the conservative layer calculation and adds
`scanByMatches` for the same imported program. This shows when to count
a fixed stopping charge instead of reserving a whole layer. In private
WSL slot 1 the independent proof and full guide both passed.
`#print axioms` for the separate proof and both guide scans reported
only `propext`, `Classical.choice` and `Quot.sound`.

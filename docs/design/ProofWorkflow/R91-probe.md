# R91 — table-selected recursive scans

Use `Cascade.scanNext` in `Examples/Language/SelectedCalls.lean`. Keep
`cascadeReady`, `cascadeBudget` and `cascadeBounds` unchanged. The existing
proof supplies `scanBounds c d key m` up front, so rerunning it would
exercise no normalization. In a private proof of the same bound, specialize
the second `scanBounds` and `scanTotal` at the actual local `nextLen` while
still inside the continuation. Keep the original Wrapper embedding.

* The first `scanTotal` identifies `hits = hit a b key len` and restores
  the heap. At that index, `Buffer.Contents.read_of_getElem?_eq_some`
  applied to the table observation and selected entry proves a read of
  `m`. Compare with the actual successful read by constructor injectivity
  to obtain `nextLen = m`. Use this also to justify the second input from
  the existing readiness proof. No additional range or separation premise.
* Before leaving the continuation, rewrite only the second charge and
  depth from `scanCharge c d key nextLen` and `scanLevels c d key nextLen`
  to their versions at `m`. Retain both recursive counts, the table read,
  return, entry initialization and maximum of the two scan depths exactly
  as in `cascadeBounds`. If the driver already substitutes `m` during
  read selection, report that ordinary route as sufficient.

For a meaningful refusal, keep the second input justified but withhold the
local equality from price normalization while inferring an outer budget.
An unresolved local `nextLen` must not escape. A fixed comparison goal
or a read already reduced to `m` would invalidate this control. The
existing wrong-index check separately rejects a lookup at `len`.

The selected prefix itself matters. In `DependentCalls.lean` the first
count's return determines the next prefix. In `WorkDepth.lean`, `run`
counts actual matching cells. An all-matching prefix can recurse through
every cell, whereas a last-cell mismatch stops immediately. Retain the
dependence on the selected entry or provide a separately proved upper
bound. Heap preservation alone cannot determine either count.

## Private validation after the R91 build

Used the inner caller `Wrapper.scan` from `Examples/Language/DependentCalls.lean`.
Its first result is the second argument length directly, so no table
selection can substitute the external `m` before price inference.
The scratch copy retained the original program, `scanTotal`, `ready`,
`scanBounds` and imported Trailing table. The initial elaboration issues
were `LE (Value Trailing.signatures[Trailing.countId].result)` and an
undetermined array index type. Explicit Nat annotations resolved both.

* By `FunctionTotal.consequence` on the existing private `countTotal`,
  expose only `hits ≤ b.size ∧ finish = h`. The packaged proof takes
  `run a key len ≤ b.size` explicitly. The interactive proof obtains
  it directly from `ready`. Both retain the real second input proof.
* Supply `bounds a key len`, that weaker first contract, and the two
  families `bounds b key`, `countTotal b key`, via
  `Wrapper.imports.Trailing.embedding`. The families specialize to the
  actual local return. For the positive subcase assume the second array
  contains no key, expressed as `∀ i : Nat, b[i]? ≠ some key`. Cases on
  the prefix and the defining equation of `run` prove
  `noHits : ∀ n, run b key n = 0`. This is a domain-specific identity,
  with no change to the general scan theorem.
* Both `function_budget%` and `ram_source_calls +local` with
  `simp [noHits b key absent]` verified work
  `countWork (run a key len) + countWork 0 + 4 + 2` and depth
  `max (run a key len + 1) (0 + 1)`. The second stopping test, both
  wrappers and the caller's return and initialization remain charged.

For unrestricted `b`, supplying only `Nat.add_zero` reached the exact
price diagnostic after selection and domain checks.

```text
the continuation's work cannot be fixed before the call
  callCost Wrapper.program (Wrapper.imports.Trailing.map.toFun Trailing.countId) (core (run b key value✝) + 2) +
    (2 * fieldCount Ty.nat + 2)
Supply a price identity or prove a separate uniform bound.
```

This identifies the leaking operand and suggests an appropriate remedy.
The weaker contract allows different prefix lengths, whose matching runs
can differ. The exact original postcondition would still recover a fixed
prefix. In the positive context, `fail_if_success` also rejected omitting
the identity and giving only `core (run b key n) = core 0`.
The separate work-only run isolated the second check precisely.

```text
the continuation's depth cannot be fixed before the call
  max (run b key value✝ + 1) 0
Supply a price identity or prove a separate uniform bound.
```

The clean scratch module passed under the slot 1 lock, pinned WSL path,
`LEAN_NUM_THREADS=1` and `lean -j2` with unchanged limits. Scratch
`#print axioms` on the two direct and packaged bounds, inferred package,
weakened contract and original `scanTotal` listed only `propext`,
`Classical.choice` and `Quot.sound`. The no-match lemma used only
`propext`. No public Lean edits or shared builds.

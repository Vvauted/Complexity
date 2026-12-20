# R62 measured stores guide

## Design and independent check

Use two Boolean views of the same object. The writer and reader may
use different offsets and local indices. Their absolute cell coordinates
must agree. The source program stores the input bit and returns the value
read through the second view. It needs no algorithm imports.

The budget-free `published` proof obtains the actual store and updated
destination contents from `Contents.write_exists`. The second view's
validity, bounds and the two alias equations let `Heap.read_write_alias`
produce the read on that store's returned heap. Simplifying the generated
source equation gives the actual bit and final heap. No answer, successful
store or post-store observation is assumed.

A preliminary scratch proof sequenced `ArenaMeasured.seq`, `write`,
`read` and `ret` explicitly, deriving both index fits by transitivity.
The checked chapter selects the pair of equations from the source proof
with `arena_return_step +access using [accesses]`. It no longer constructs
the intermediate state, derives either index width or repeats the bit
range for the write, read and return. There is no private sequencing rule.
The author still supplies the two view lengths and the Boolean encoding
range. Unfolding the inferred price by `rfl` gives

```lean
writeCodeSize + 2 + (readCodeSize + (2 * fieldCount .bool + 2))
```

The price is fixed outside the inputs and width. This is an identity of
body bounds. The measured judgment retains the entry cursor at return
and uses no internal call levels. It does not price a launch or prove
a minimal instruction count.

## Refusal checks

Each `fail_if_success solve` in the chapter was also exercised without
the rejection wrapper in scratch to inspect the actual residual.

| Probe | Remaining goal |
| --- | --- |
| `+reads` with both equations | The original sequence beginning with the store |
| Only the initial reader observation after the correct write | The read with state heap `finish` |
| A successful store of `!bit` at the same index and that store's matching read | The original store sequence |
| Remove the reader descriptor fit | `src.length < 2 ^ w` |
| Fix the price to zero | The store sequence with bound zero |

The wrong payload path uses the same source proof at the opposite bit.
Its store and read are genuine. A stale observation fails even with an
unchanged view handle. The tests check the automation's stopping points.

## Validation

The final Windows chapter copied to isolated WSL scratch passed without
warnings against the pinned public r62-api modules. Each invocation used
slot 1 with the exclusive lock, `LEAN_NUM_THREADS=1` and `lean -j2`.
A separate scratch check exposed the wrong write and read as local
equations before the correct pair. Plain `arena_return_step +access`
then closed the proof. Scratch `#print axioms` on both `published` and
`price` reported only `propext`, `Classical.choice` and `Quot.sound`.
No registration or shared build was performed.

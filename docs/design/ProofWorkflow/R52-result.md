# R52 dependent calls

## Design

Reuse the recursive trailing-run algorithm unchanged. Scan a prefix of
the first view, then use its matching length as the prefix length of
the second view. The views may overlap. Both observations are on the
same initial heap and the first count must return that heap and the
specific length. Require only that the selected second prefix fits.

First check generated source contracts against the existing evaluation
theorem. For resources pass the original pairs through one import
embedding. Sum the work of the two calls and use the maximum of their
nesting requirements. Test rejection when the returned length is unknown.
The coordinator owns the driver and shared builds. This consumer checks
fact reuse and composition within the 25/25/20/15/10/5 priorities.

## Source and adaptation

The generated `scan_total_iff` and `scan_eq` exposed the imported actions.
Rewriting with `bind_pure` under the first binder failed. Ordinary
`source_eval` simplification with both existing `count_eval` instances
proved the result and unchanged heap directly. The only private theorem,
`countTotal`, packages the same public evaluation via `count_total_iff`
with an indexed value equality and heap equality. There is no recursive
reproof or relocation helper. The local `heapOnly` consequence deliberately
forgets just the value for the negative check.

The first public driver lacked paired import syntax. The updated driver
accepted one `via Wrapper.imports.Trailing.embedding`. The imported slot
uses `map.toFun Trailing.countId` in the explicit work formula. There is
no generated imported `countId` alias. After destructuring the incoming
facts, neither environment simplification nor substitution is necessary.
The author supplies the ordered contract instances, the two size facts
and observations, and the outer resource expressions. The first result
and heap are fresh in the second input. Their equalities come from the
first postcondition.

Only `budget` remained after the chain. Each `countWork` abbreviates
the linked call charge at `core hits + 2`. The compiler charges
`2 * fieldCount Ty.nat + 2` for the return and the enclosing function
adds two. `ram_bound [countWork]` closed the sum. Depth closed directly
with the maximum of the two hit counts each raised by one. These bounds
do not establish a word width, machine capacity or a complete launch.

## Validation

The exact file passed locked WSL `lean -j2` on the shared public path.
Scratch `#print axioms` for `countTotal`, `scanTotal` and `scanBounds`
reported only `propext`, `Classical.choice` and `Quot.sound` after the
budget was closed. An early scratch command used a stale chapter filename
and was rerun on the consumer. A scratch control generator initially
included an extra namespace end. The corrected controls below failed
only with open proof obligations.

* Dropping either the result equality or the second size proof left
  `h.body.resourceInput` then `h.body.input`, both asking for
  `k = key ∧ value = run a key len ∧ ys.Contents heap b ∧ value ≤ b.size`.
  The result control is retained in the source. Trying arithmetic before
  `done` avoids an unreachable check on the first nonnumeric goal.
* Reversing the pairs also left `h.resourceInput` and `h.input` before
  those two second-call domains. The first now requested contents of
  `b` on `xs` and the second requested contents of `a` on `ys`.
* Reducing the return allowance to three left `budget` alone. Zero depth
  left `capacity` alone, requiring the maximum of the first raised depth
  and the maximum of the second raised depth and zero to be at most zero.

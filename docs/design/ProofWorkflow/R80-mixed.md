# R80 A conditional store between two traversal calls

## Independent design

The private caller imports the public `Implementation` table from
`Examples.Language.Traversal`. It uses the same mutable traversal twice.
The left view can share an object with the right view. Both are borrowed.
The branch tests a prefix endpoint, independent of the traversal values.

```lean
source_program Batch importing Implementation where
  def process (xs : Buffer Nat) (ys : Buffer Nat) (i : Nat) (stop : Nat) (limit : Nat) : Bool := do
    Implementation.boundedMap xs limit
    if i < stop then
      xs.set i 0
      Implementation.boundedMap ys limit
      return true
    else
      return false
```

The selected domain on the original heap `h` is
`xs.Contents h a ∧ ys.Contents h b ∧ xs.Disjoint ys ∧ i < stop ∧ stop ≤ xs.length`.
The two comparisons justify selection and index validity. Neither
intermediate heaps nor observations of a future state are input data.
The result on this domain must be true. For `f x = min (x + 1) limit`,
the left result is the mapped array with cell `i` cleared and the right
result is `b.map f`, both on the final heap.

## First paired blocker

The initial public paired path and inferred budget used the same pairs
in this order with `via Batch.imports.Implementation.embedding`.

```lean
[(boundedMap_workDepth a, boundedMap_total_frame a),
 (boundedMap_workDepth b, boundedMap_total_frame b)]
```

After `ram_source_bounds_intro (xs ys i stop limit)` and unpacking the
domain, `ram_source_calls using` reached the true arm. Both this
interactive step and `function_budget% Batch.program Batch.processId on
(Batch.process_onArgs (ready a b)) using` reported a missing successful
observation at the write. Its heap is projected from the state extended
by the comparison result. It is the fresh heap returned by the first
traversal. The operation is `middle.write xs i 0`. An entry-heap write
cannot supply that equation.

## Source path and the intermediate state

The direct source proof uses `FunctionTotal.of_wp` and introduces the
actual arguments and initial heap. With only the two comparisons the
path stopped on the store. Giving the direct length bound let it reach
the mathematical postcondition.

```lean
rintro ⟨left, right, sep, active, fits⟩
have hi := active.trans_le fits
source_path +access calls [boundedMap_total_frame a, boundedMap_total_frame b]
  via Batch.imports.Implementation.embedding
```

The printed context contained the left mapped contents on the first
returned heap, the frame from the entry heap, the actual write to a
fresh next heap, the updated contents and a cell update. The second
contract was consumed without a manual right observation. At the end
the caller still needs the second frame to retain the left result.
No read hints, intermediate inputs or resource assumptions were used.

In a separate paired attempt I applied the imported first contract
with `StmtWorkDepth.call_seq_uniform` and introduced the result,
`mid`, mapped contents and frame. Immediately invoking
`heap_write mid.write xs i 0 as next written updated` failed with
`no contents for xs at the reached heap`. This attempt used the raw
postcondition from the rule. The driver's projection of the actual
view matters in addition to constructing a write.

## Split proof comparison

To locate the author work I introduced both imported proofs explicitly
with `ram_source_imported%` and the two `renameCalls` lemmas. The first
discarded-result rule needed the work of the suffix and depth two.
After introducing its postcondition I changed the two projections to
`xs.Contents mid (a.map f)` and `xs.PreservesOutside h mid`. I derived
the mapped bound using `left.size_eq` and `Array.size_map` and obtained
`⟨next, written, updated⟩` from `mapped.write_exists`. This constructs
the equation at the actual intermediate heap. A write of the same
payload at the entry heap could not replace it.

I checked the remaining call once with
`Buffer.PreservesOutside.write written ys b sep (frame.contents sep right)`
and once without this explicit handoff. Both passed. My initial
field-notation projection on the partially applied write theorem failed
because it was already a function over the observed view and contents.
The first successful split scripts included redundant trailing tactics
that Lean reported as unused. These scripts were diagnostic only.

## Direct r80-effects result

The original two explicit pairs now succeed from the initial domain
alone. The interactive route left the work comparison against my named
formula. `case budget => exact Nat.le_refl _` closed it. Depth closed
in the driver. The independent `function_budget%` route inferred both
prices without a caller-provided write, intermediate heap, second
input proof or size conversion. A checked `rfl` identifies the whole
pair with the formula in the example.

There is still a source-side difference. Omitting the direct length
fact `active.trans_le fits` under `FunctionTotal.of_wp` left the WP
at the store. The diagnostic requested
`args.tail.tail.head < (a.map f).size`. The same omission inside a
negative test initially left one blocked WP instead of a call input
and a postcondition. A count alone cannot identify a missing premise
unless the successful path has been checked separately. The retained
length fact is derived from the entry conditions and assumes no result
of the first traversal.

## Published consumer and validation

`Examples/Language/TraversalSteps.lean` keeps the independent total
contract and inferred budget for the selected branch. The only
remaining mathematical work after the source path is to identify
the two final arrays. For the left array the author unfolds
`Array.setIfInBounds`, uses `heap_frame` on the in-range case and
rules out the other case by length preservation. The right result
is supplied by the second contract. Nothing here gives a budget
for the false branch outside the stated domain.

Let `visit n` denote the charge at the imported function index in
the caller's actual program with `boundedMapBodyBound n`. The checked
identity uses

```lean
let afterClear := visit b.size + 2 + (2 * fieldCount .bool + 2)
(visit a.size + 2 + (4 + ((writeCodeSize + 2 + afterClear) + 3)) + 2, 2)
```

Both discarded calls and the store include their sequencing jumps.
The comparison, true branch, Boolean return and caller initialization
remain charged. The depth uses the traversal's internal increment
call and the caller's traversal call. No generated price depends on
an intermediate heap.

The public source controls remove separation and the comparison
independently. The budget control replaces only the first framed
contract with `boundedMap_total a`. In scratch, asking for the
inferred property with one unit less work or depth one failed.
These are checks on the certificate and do not establish optimality.

The candidate with private controls passed in isolated WSL slot 2
under the exclusive lock with `LEAN_NUM_THREADS=1` and `lean -j2` on
r80-effects. A private interactive check against the inferred price
closed directly, leaving an unused trailing reflexivity tactic warning
only in scratch. `#print axioms` for `process_total`, `processBudget`
and the private interactive theorem `checked` reported only
`propext`, `Classical.choice` and `Quot.sound`. The published declarations
matched the checked source apart from blank lines. No entry point,
index, prior example, shared build or proof setting was changed.

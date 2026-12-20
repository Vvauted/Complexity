# R81 repeated traversal contracts across writes

## Consumer

`SelectedCalls` obtains its next prefix by reading a table after a
heap-preserving call. I used the existing `Alternating.adjust` from
`Examples.Language.FramedCalls`. All three calls discard their unit
result. They reach the same imported `Implementation.boundedMapId` with
different heap evidence, and the function returns the second view. The
first and third calls even use the same buffer handle. The existing
measured proof supplies real word and cursor evidence. The scratch
proofs here concern source totality and conditional work and depth.

Use arbitrary arrays `a b` and the first cap `p`. Bind the runtime cap
to `p` in the input and retain the original observations
`xs.Contents h a`, `ys.Contents h b` and `xs.Disjoint ys`.
The second cap `q` stays arbitrary. Write `A = updated p a` and
`B = updated q b` using the example's actual map.

| Reached call | Required domain for both proofs | Evidence |
| --- | --- | --- |
| `boundedMap xs p` | `xs.Contents h a` | Original left observation |
| `boundedMap ys q` | `ys.Contents h₁ b` | First call's frame, separation and original right observation |
| `boundedMap xs q` | `xs.Contents h₂ A` | First call's output and second call's frame with reversed separation |

The last postcondition gives `xs.Contents h₃ (updated q A)`.
Its frame transports `ys.Contents h₂ B` to the actual final heap.
The return is `ys`. No heap equality or assumption of distinct physical
objects is needed.

## Current explicit path

With `Examples.Language.TraversalDepth` the pairs are
`(boundedMap_workDepth t, boundedMap_total_frame t)` for
`t = a, b, updated p a`, all via `Alternating.imports.Implementation.embedding`.
The ordered `source_path calls` proof needed only the three totals plus
`⟨rfl, by assumption, by buffer_frame⟩` for both arrays and the returned
handle. The ordered `function_budget%` proof accepted all three pairs.
The interactive `ram_source_calls` proof retained the example's
`price a.size b.size + 2` and depth two. The additional two instructions
initialize the wrapper. Unfolding `price`, `passPrice`, `updated` and
using `Array.size_map` aligns the third charge. No traversal implementation
was unfolded.

## Selection cases

* Reuse was checked by setting both initial mathematical arrays to
  `a` while keeping distinct disjoint views. The same two local proofs
  `first := boundedMap_workDepth a` and `f := boundedMap_total_frame a`
  worked twice in `[(first, f), (first, f), (last, t)]`. The second
  application still needs a fresh proof of contents at its current
  heap. An unordered collection should retain the candidate and
  recheck its domain each time.
* With general `a b`, both `boundedMap_total_frame A` and
  `boundedMap_total A` apply at the last call. I checked two complete
  budgets differing only in this final specification. Their work and
  depth projections agree by `rfl`. The latter post omits the frame
  needed to preserve the returned view's contents. This is genuine
  ambiguity even though the input, callee, prices and unit result
  agree. Require explicit selection when both are supplied. At an
  earlier call the same ambiguity cannot be resolved by looking ahead
  for a frame that would make a later proof succeed.
* The destination tables `Alternating` and `Ramp` both import this
  exact traversal. I checked equality of the two mapped
  `boundedMapId` numeric indices by `rfl`. Replacing the embedding
  with `Ramp.imports.Implementation.embedding` failed on both the
  source and resource paths. Test the actual destination program as
  well as the index before attempting a precondition.

## Refusals and remaining work

With all three work/depth contracts transported into the actual target
using `ram_source_imported%` and `FunctionWorkDepth.renameCalls`,
`ram_source_bounds +local` alone could not close the chain. It lacks
the functional postconditions used by the ordered proof. Removing
the frame from either of the first two totals left extra input
obligations on the source path. Reusing the old left contents at the
third call also failed. For the paired proof I independently replaced
the last resource or last total with its original left-view version
and tested a missing last pair. None closed, with the same final
price simplification available. Equal array lengths do not authorize
reusing a stale domain.

Probe each candidate on the reached environment and heap in isolation,
including the source and resource inputs. Keep the actual postcondition
only after successful selection. Deduplicate repeated presentations of
one contract without merging distinct posts. A failed candidate's pending
input must never serve as evidence for a subsequent attempt. The
unordered ambiguity refusal is a proposed test for the future interface.
The current checks demonstrate the two applicable explicit routes.
The author still supplies separation, observations, the cap parameter
used to instantiate the updated array, and any word or execution bounds
needed separately.

The final private WSL `Repeated.lean` run passed with pinned public modules,
the exclusive slot 2 lock and unchanged settings. The foreign-table
failure preceded the trailing simplifier, giving one unreachable-tactic
warning. `#print axioms` for `checkedSource`, `checkedBudget`, `paired`,
`reused` and `otherPost` reported only `propext`, `Classical.choice`
and `Quot.sound`. This initial investigation changed only the report.

## Published selector and integration

The first r81-select run failed in both `function_budget% … +local` and
`ram_source_calls +local` with `expected a determined selected call input`.
The message did not identify a particular traversal. Inspecting the first
sequence rule showed resource and source input goals followed by the
continuation and price comparisons. After the r81-data change to skip
non-propositional placeholders in the input solver, the unchanged
`Select.lean` passed for both interfaces.

`Examples.Language.AlternatingBudget` now proves `adjustTotal` using the
ordered source path and `adjustBudget` with the unordered selector. The
first supplied source contract belongs to the last visit. The bridge is
`Alternating.imports.Implementation.embedding`. No private transport or
frame adapter is needed. `adjustBounds` uses `Array.size_map` to identify
the cost of the last pass, yielding the original `price a.size b.size + 2`
and depth two. The outcome of the source proof still specifies both
arrays at the final heap and returns the right view.

The interactive `repeated` proof gives the selector each of two source
and two paired contracts once. The first pair works on the initial left
view and on the right view after the first update. The last pair applies
to the updated left view after the right write. Three guarded checks
exercise the selector itself.

* Adding `boundedMap_total (updated cap a)` competes with the framed total
  on the third call. The two explicit derivations above establish that
  either final specification suffices for the same prices.
* Omitting the last resource contract leaves only the original contents
  domain for the third visit. That initial observation cannot justify
  the updated view at the current heap.
* The Ramp embedding has the same numeric helper index, checked by
  reflexivity, but targets another table. It cannot serve the first call.

The complete module passed without warnings in the pinned slot 2
environment after r81-data. The Windows source matched the private
copy with only the appended queries removed. `#print axioms` for
`adjustTotal`, `adjustBudget`, `adjustBounds` and `repeated` reported
only `propext`, `Classical.choice` and `Quot.sound`. No registration,
shared build, setting change or library edit was needed.

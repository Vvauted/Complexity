# R99 • Two calls on adjacent intervals

The [guide](../../ComplexityDocs/Verification/BranchSteps.lean) reuses
`Peak.Divide.peak`, `Peak.layer` and the binary split library. The
principle inducts on the length. Its divide handler retains `2 ≤ n`
and direct hypotheses at `n / 2` and `n - n / 2`. The starting index
stays quantified inside each motive so the second call can move it.

## What was shared

I first checked both motives by applying the two transition lemmas and
projecting positivity by hand. With `branch_steps%` each handler receives
the original arguments, then the first transition and its positivity
proof, then the second transition and its positivity proof. The leaf
handler is unchanged. Both clients use both child hypotheses.

* `returnedCell` proves that a nonempty call returns the value at an
  index in its interval and preserves the actual heap. Positivity admits
  both recursive calls. The source comparison still chooses the witness.
* `measuredInterval` proves the measured body bound, including empty
  intervals, with the original depth, work and cursor. Positivity now
  justifies `work_split`. The local layer, word ranges, addition of the
  two sizes and the leaf price remain explicit.

Both use the same end-bound proof at their respective offsets. The
author still proves strict descent in the original induction, states the
interval relation and proves it for each child. No new program, source
contract, runtime assumption or execution adapter was introduced.

## Matching boundaries

The first scratch source statement used ambiguous element syntax after
`.ok`. Explicit `getElem` resolved it. With the first driver, a transition
starting in implicit `{n : Nat}` produced “apply the supplied principle
and transition families to their fixed parameters”. Using `@` preserved
the binder. The guide uses explicit `(n : Nat)`.

The initial relation used three natural arguments. The right transition
`Child n (n / 2) (n - n / 2)` also exposed the left length as its offset.
The driver reported “several transitions apply” for `n` and `n / 2`.
This is a genuine ambiguity in position-based matching. The final
relation takes a map from the parent base to the child base. Thus only
the two lengths are natural indices. The maps are exactly `id` and
`fun lo => lo + n / 2`, with no offset conversion in either client.

## Private checks

On the pinned slot 2 path the copied Windows chapter passed and matched
by `cmp`. Unguarded checks with only the first rule or with a second
rule requiring even length both reported “no supplied transition” at
`n - n / 2`. With only the second rule the error identified `n / 2`.
An induction hypothesis alone supplies no transition. The chapter retains
the missing second rule and absent parity guard as checked refusals.

`#print axioms` for the original and enriched principles and all three
transition proofs reported only `propext` and `Quot.sound`. Both client
proofs also reported `Classical.choice`. No option changes or shared builds.

# Bisection over the largest requested prefix

The existing `Peak.packaged` uses two subintervals determined before
either return. The traversals in `Alternating` change values but preserve
the sizes that determine their prices. Neither needs a new inequality.
The [new caller](../../../Examples/Language/DependentPeak.lean)
imports the real `Divide.peak` from `Examples.Language.PeakBudget` and
invokes it twice.

```lean
source_program Requests importing Divide where
  def largest (requests : Buffer Nat) (data : Buffer Nat) (count : Nat) : Nat := do
    let len ← Divide.peak requests 0 count
    let result ← Divide.peak data 0 len
    return result
```

Take observations of arrays `a` and `b` on one initial heap, with
`count ≤ a.size` and each request bounded by `b.size`. Reads permit
overlapping views. The first call preserves the heap. Its `IsPeak`
witness either identifies a real cell or gives zero for no requests.
`Requests.largestTotal` retains both maxima on the original heap,
with a common intermediate length `m` satisfying `IsPeak a 0 count m`,
`m ≤ b.size` and `IsPeak b 0 m result`. This includes empty requests
and an empty selected prefix. No resource allowance determines an input.

The useful lemmas transport `len ≤ b.size` separately through
`BinarySplit.work toll` and `BinarySplit.depth`. For work prove
monotonicity of `max 1 (2 * len - 1)` by arithmetic and multiply by
the same toll. For depth use `Nat.clog_mono_right 2`. A general
automated descent through subtraction is unnecessary.

## Actual proof obligations

The first design fixed the request count to the full array. Allowing
any legal count also tests the distinction between an in-scope argument
and a returned value. The table-wide safety hypothesis is explicit on
the public results. It covers all legal counts. The data values are
unrestricted. No additional width, launch or separation condition was
used. As with `peak_bounds`, the resource statements concern realized
returns. The source proof is independent of the budget.

The private adapters are part of the author effort. `prefixInput` names
the zero offset and length condition. `prefixTotal` specializes
`peak_total` by consequence. `prefixBounds` projects the existing
`measured` proof for the actual argument length, supplying the interval
fact `0 + n ≤ a.size`. The exact-entry theorem `peak_bounds` alone
expects an environment and heap fixed in advance. An early attempt
to destructure `Env` as a tuple failed because it is a function.
`ram_source_bounds_intro` supplied its typed arguments directly.
`requestTotal` uses `IsPeak.empty` and `IsPeak.attained` to recover the
data bound. The final source proof identifies the witness returned by
the first call and reuses both observations.

With identities alone the first remaining charge was
`callCost program (imports.Divide.map.toFun Divide.peakId) (work toll m + 2) + 4`.
The length comes from the first call and appears under the second
argument environment's `tail.tail.head`. Giving a theorem with premise
`m ≤ b.size` while exposing only `Nat.add 0 m ≤ b.size` failed to fix
that work. The prefix contracts now expose the actual bound directly.
The proof needs no rewrite of generated arguments.

* `Requests.budget` uses `function_budget%` with work and depth lemmas
  for each array. `largestBounds` checks the generated pair directly.
  The work is `charge a.size + (charge b.size + 4) + 2` and capacity is
  `max (depth a.size + 1) (depth b.size + 1)`.
* `Requests.largestAtCount` uses `ram_source_calls +local` and only
  `upper [workMax b, depthMax b]`. The first charge and depth retain
  the actual count. Introducing the input as one hypothesis initially
  left no provable resource domain. Destructuring the original range
  and observations exposed them for selection. Both final comparisons
  close by reflexivity. No second induction, call-cost transport or
  intermediate heap proof was needed.

## Validation

The complete module passed in private WSL slot 1 with the pinned
public imports, shared exclusive lock, `LEAN_NUM_THREADS=1` and
`lean -j2`. The published text matches the checked copy without the
scratch commands. `#print axioms` on the five private proof helpers,
`largestTotal`, `budget`, `largestBounds`, `largestAtCount` and the
separate initialization comparison showed only `propext`,
`Classical.choice` and `Quot.sound`.

Unguarded checks on both interfaces rejected the weaker first result
without the length bound and a missing data observation at resource
domain selection. Omitting either inequality left the corresponding
continuation work or depth unfixed. The public example retains the
missing length and missing depth checks. Dropping the second call's
frame gave a capacity type mismatch.

Direct reflexivity against a work allowance one instruction short
reached the default recursion limit. That run provides no refusal
evidence. The published check instead proves that the generated work
exceeds the proposed allowance by comparing the projection with its
independent formula. This verifies the budget calculation without
claiming it is a lower bound for every execution. No limits changed.

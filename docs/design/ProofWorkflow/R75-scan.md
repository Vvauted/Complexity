# R75 table-selected prefix between dependent scans

## Consumer and domain

In private scratch I imported only `Examples.Language.DependentCalls` and declared a source wrapper importing `WorkDepth.Wrapper`. It scans a first pair of views, uses the resulting suffix length as a lookup key and applies the table's prefix policy to a second pair.

```lean
let hits ← Wrapper.scan xs ys key len
let nextLen ← prefixes.get hits
let result ← Wrapper.scan us vs key nextLen
return result
```

Write `hit a b key len = run b key (run a key len)`. For mathematical arrays `a b table c d`, key, initial length and selected prefix `m`, the tested domain at actual inputs `k n` and heap `h` was

```lean
ready a b key len xs ys k n h ∧ prefixes.Contents h table ∧
table[hit a b key len]? = some m ∧ ready c d key m us vs k m h
```

Only the selected entry needs to exist. The second readiness condition supplies `m ≤ c.size` and `run c key m ≤ d.size`, together with contents and key equality. No monotonicity of the table, fit of all entries or separation of read-only views is needed. The two calls each invoke the existing wrapper containing two recursive counts.

## Checked source and failed budget

`cascadeTotal` applied `Wrapper.scan_total_iff` to each existing `scanTotal`. The first postcondition gives `first = hit a b key len` and `middle = h`. After substituting these, `Array.getElem?_eq_some_iff.mp selected` provides a legal index and the element equality. Rewriting with `seen.read idx` and that equality gives the required read. The second contract then returns `hit c d key m` and the original heap. This source proof has no resource premises.

The current `function_budget%` on this domain with

```lean
using [(scanBounds a b key len, scanTotal a b key len),
       (scanBounds c d key m, scanTotal c d key m)]
via Cascade.imports.Wrapper.embedding
```

failed with `expected a value-binding or discarded-result call`. In `CallInputs.pairedCall` the next statement is a read. The first pair has already opened the continuation. The second pair must stay available until its call is reached. The existing separate `StmtCostBound.read_of_success` and `StmtDepthBound.read_of_success` give the intended shape for a paired continuation with a fresh payload and a proof at the actual state.

## What the input solver needs

A separate checked `nextInput` isolated the later call's precondition. The generated read supplies `loaded : middle.read prefixes first = .ok actual`. The caller additionally needs the following mathematical consequences.

1. Derive `point : h.read prefixes (hit a b key len) = .ok m` from the selected table entry and its contents. A domain stated directly with this point observation would spare the driver any array lookup mathematics.
2. Use both equations from the first postcondition. After `subst first middle`, the two reads agree on type, heap, view and index.
3. Expose `have identified : actual = m := Except.ok.inj (loaded.symm.trans point)` to all input leaves. Even with the postcondition substituted, `ram_call_input` alone stopped at `actual ≤ c.size`. Solving an equality leaf locally did not make that equality available to its sibling range goal.
4. With `identified` and the second `ready` unpacked, `ram_call_input` closed `ready c d key m us vs k actual middle` after substitution. The probe unpacked the conjunction explicitly and supplied the point observation and payload equality. These steps remain author work in this baseline.

A useful API would retain the actual successful load equation, expose equality to an already observed matching payload once for the whole continuation and let the author supply the point observation interactively if needed. Keep all three facts scoped to the reached state. A read in an old heap cannot stand in for one in the new heap without checked transport.

## Checks and next integration

The private `Next.lean` check passed in WSL slot 2 with pinned imports, one locked `lean -j2` process and unchanged options. Both `#print axioms` queries reported only `propext`, `Classical.choice` and `Quot.sound`. Guarded failures included clearing the first result equation or the heap equation before substitution, leaving the payload equality implicit after substitution, and clearing the range premise even with the payload equality. These test the current solver's limits. They do not establish completeness or certify the blocked budget.

When the API is available, test the original chain against the two embedded wrapper contracts. Let `W₁,W₂` and `D₁,D₂` denote the existing wrapper work and depth at their selected arguments. With `C` the relocated outer call charge for the wrapper, check work `C W₁ + (readCodeSize + (C W₂ + 4)) + 2` and depth `max (D₁ + 1) (D₂ + 1)`. These are proposed checks, pending the paired derivation. Reject a different table view or address, missing postcondition component, missing or wrong contract, skipped read charge and insufficient nesting. A fresh payload alone cannot set a price outside its scope. Word fits, launch memory and machine realization remain separate from this conditional price.

The initial consumer investigation made no public Lean changes or shared builds.

## Follow-up on the selected table entry

No existing public rule directly combined optional lookup with the observed
buffer read. The new `Complexity.Language.Heap.ReadOption` imports only
`Complexity.Language.Heap`. It obtains the legal index and value equality
from `Array.getElem?_eq_some_iff` and rewrites with `seen.read hi`.
The checked interface, with namespace qualifiers shortened, is

```lean
#check @Complexity.Language.Buffer.Contents.read_of_getElem?_eq_some
-- ∀ {τ : CellTy} {buffer : Buffer τ} {heap : Heap} {a : Array (CellValue τ)},
--   buffer.Contents heap a →
--   ∀ {i : Nat} {x : CellValue τ}, a[i]? = some x → heap.read buffer i = Except.ok x
```

The explicit application checked in scratch was
`@Buffer.Contents.read_of_getElem?_eq_some τ buffer heap a seen i x selected`
after opening `Complexity.Language`. The two explicit proof inputs suffice
in dot notation as `seen.read_of_getElem?_eq_some selected`. This supplies
`point` above. The postcondition must still identify the heap and address
before relating the fresh payload to the selected value.

The module compiled to a private slot 2 object with the pinned imports.
The initial separate import check encountered a scratch search path
shadowing the public `Heap.olean`. Copying that pinned object into the
private overlay resolved it. The import check passed, including refusal
of a changed heap or index, and the module source matched Windows.
`#print axioms Complexity.Language.Buffer.Contents.read_of_getElem?_eq_some`
reported only `propext`, `Classical.choice` and `Quot.sound`. No umbrella
change, scan migration or shared build.

## Integration against the published r75-option driver

`Examples.Language.SelectedCalls` now checks the original table domain.
The first attempt with the published driver accepted the same two
`(scanBounds, scanTotal)` pairs and `Cascade.imports.Wrapper.embedding`
that stopped at the read in the initial investigation. No interactive
point equation, manual payload equality or private input adapter was
needed in `cascadeBudget`. The author supplies the selected optional
lookup, actual contents and readiness for both calls, including both
length bounds for the second scan. The independent source proof
`cascadeTotal` uses the first result and heap equations and
`seen.read_of_getElem?_eq_some selected` before applying the second
source contract. It concludes with the selected result and original heap.

`cascadeBounds` checks the proposed formula directly by
`(cascadeBudget a b table c d key len m).property`. Each `scanCharge`
uses the relocated wrapper index with its existing two count charges,
return and initialization. The enclosing work adds the intervening
`readCodeSize`, scalar return and initialization. The peak is the
maximum of the two `scanLevels`, each including the wrapper call level.
This checks equality to the inferred bound by conversion. It makes no
claim of exact runtime for every execution.

The public `#check_failure` substitutes `table[len]? = some m` for the
lookup at the actual first result while retaining both caller domains,
the table contents and the same two contracts. This unrelated entry
was rejected. Earlier controls above concern the isolated input proof.
Realization, word fits and machine launch remain separate.

The private WSL slot 2 check passed with the public pinned imports and
unchanged settings. The Windows file matched `Exact.lean` byte for byte
after removing only the three appended axiom queries. `#print axioms`
for `WorkDepth.cascadeTotal`, `WorkDepth.cascadeBudget` and
`WorkDepth.cascadeBounds` reported only `propext`, `Classical.choice`
and `Quot.sound`. No registrations or shared builds.

# R86 finite families for a measurement witness

## Interface

Import `Complexity.Computability.Ram.Compiler.Language.Arena.Measured.WitnessWidth`.
All five declarations are in `Ram.LanguageCompiler.WitnessWidth`. The only
import in the module is `Init.Data.List.OfFn`. No exact family API was
found in the project. The existing input maximum belongs to an array
layout. The new threshold uses `List.ofFn` on `Fin n` followed by
`List.max?` with default zero. Each index supplies its own proof of
validity. No default element or index outside the domain is evaluated.

The checked argument order for elaboration is

```lean
maximum (n : Nat) (f : ∀ i : Nat, i < n → Nat) : Nat
scalar_lt (v : Nat) {w : Nat} (sufficient : v ≤ w) : v < 2 ^ w
scalar_le (v : Nat) {w : Nat} (sufficient : v ≤ w) : v ≤ 2 ^ w
all_lt (n : Nat) (f : ∀ i : Nat, i < n → Nat) {w : Nat}
    (sufficient : maximum n f ≤ w) : ∀ i (hi : i < n), f i hi < 2 ^ w
all_le (n : Nat) (f : ∀ i : Nat, i < n → Nat) {w : Nat}
    (sufficient : maximum n f ≤ w) : ∀ i (hi : i < n), f i hi ≤ 2 ^ w
```

For `mkAppM`, supply `#[v, sufficient]` or `#[n, f, sufficient]`.
The upper endpoint of the supplied comparison determines the implicit
width. `Nat.lt_two_pow_self` discharges the scalar step. Membership of
the chosen index and `List.le_max?_getD_of_mem` supply the family step.
The weak forms follow from the strict ones.

## Checked scope

* For arbitrary `f` with length zero the maximum reduces to zero by
  reflexivity. The strict family theorem applies even at width zero.
* The proof-dependent family `fun i hi => a[i] + 1` gave one witness
  for every valid access to an arbitrary array.
* For arbitrary `rank : Fin n → Nat` and scalar `base`, the maximum
  of `base` and the threshold for `fun i hi => rank ⟨i, hi⟩ + base`
  proved a strict scalar and a weak family bound at the same width.
* An unbounded family cannot satisfy `∀ i : Nat, i < 2 ^ w` at any
  fixed width. The scratch proof specializes at `2 ^ w`. A guarded
  attempt to use `scalar_lt` for `4 < 2 ^ 2` failed on the required
  threshold comparison. Lean also proved the negation directly.

The threshold is sufficient and can be much larger than a minimal bit
width. It supplies a local measurement witness only. Fixed launch widths,
heap observations, capacity and algorithm-specific premises remain
independent obligations.

## Validation

Private WSL slot 2 with the public pinned path, unchanged settings and
exclusive lock checked all five signatures, the above controls and a
separate object build of the Windows module. Its source matched the
tested prefix byte for byte. Both scalar theorems reported no axioms.
Both family theorems reported only `propext` and `Quot.sound`. No
shared build, launch policy, compiler constant or existing signature
changed.

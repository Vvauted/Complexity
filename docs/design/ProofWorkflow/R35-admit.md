# R35 admission rules

Import `Complexity.Computability.Ram.Compiler.Language.Arena.Series.Admission`.
Open `Ram.LanguageCompiler` and `Complexity`. All three rules live in
`ArenaSeries.Legal` and infer `plan`, `m` and `rs` from the goal.

```lean
-- Goal: plan.Legal (fun _ r => P r) m rs
exact ArenaSeries.Legal.of_mem hreq

-- Goal: plan.Legal allowed m rs
exact ArenaSeries.Legal.of_invariant (inv := I) hreq hinit step
exact ArenaSeries.Legal.of_reservation (inv := I) (used := u)
  (cost := c) (limit := L) hreq hinit hcap step
```

* `hreq : ∀ r ∈ rs, P r` with implicit predicate `P : Request → Prop`.
* `hinit : I m` for a model invariant.
* For `of_invariant`, supply
  `step : ∀ s r, I s → P r → allowed s r ∧ I (plan.next s r)`.
* For `of_reservation`, use `u : Model → Nat`, `c : Request → Reservation`,
  `hcap : u m + (Reservation.summarize c rs).peak ≤ L` and
  `step : ∀ s r, I s → P r → u s + (c r).peak ≤ L → allowed s r ∧ I (plan.next s r) ∧ u (plan.next s r) ≤ u s + (c r).retained`.

Use `(P := P)` when the membership proof is a lambda without a known result type.
A trivial invariant may use `(inv := fun _ => True)` and `trivial`.

## Engineering log

The previous public definition checks the head at the current model and
recurses at `plan.next`. Direct proofs for arbitrary lists had to generalize
the starting model, restrict the membership hypothesis to the tail, apply
the transition and carry headroom to that tail. The three rules discharge
this recursion without a private client adapter. The capacity proof uses
`Reservation.thenDo_peak_le_iff` after the first attempt used an unavailable
`Nat.add_max_distrib_left`. It transports the second inequality by the local
growth bound. A decrease or a conservative upper bound works too.

The extra work for a capacity claim is choosing the measure and reservations,
checking the initial peak and justifying the local growth inequality. Authors
must establish the actual admission predicate, including any width, separation
and safety conditions it expresses. The rule only proves `Legal`. A call
certificate and initial machine relation remain necessary for execution.
The reservation alone proves neither address extent nor access cardinality.
The sufficient check can reject a safe schedule with a loose estimate, and
even the empty schedule asks for initial usage within the limit in this rule.

Checked the two modules directly in the pinned WSL scratch under the shared
lock. Separate `#print axioms` checks reported only `propext` and `Quot.sound`
for all three results. The following standalone probe checked all three
applications. Reversing the requests keeps final reserved usage at 9 but
raises required capacity from 11 to 13. The negative checks also rule out
omitting growth evidence and substituting a weaker request predicate.

```lean
import Complexity.Computability.Ram.Compiler.Language.Arena.Series.Admission
open Ram.LanguageCompiler Complexity Complexity.Language
variable {sigs : List Signature} {p : Complexity.Language.Program sigs}
variable (plan : ArenaSeries p Nat Bool)
def c (b : Bool) := if b then Reservation.keep 2 else Reservation.scratch 4
example (xs : List Bool) (h : ∀ r ∈ xs, r = true) :
    plan.Legal (fun _ r => r = true) 7 xs := by
  exact ArenaSeries.Legal.of_mem h
example (xs : List Bool) (h : ∀ r ∈ xs, r = true)
    (step : ∀ s r, s ≤ 7 → r = true → s + 1 ≤ 8 ∧ plan.next s r ≤ 7) :
    plan.Legal (fun s _ => s + 1 ≤ 8) 7 xs := by
  exact ArenaSeries.Legal.of_invariant (inv := fun s => s ≤ 7) h (by decide) step
example (grow : ∀ s r, plan.next s r ≤ s + (c r).retained) :
    plan.Legal (fun s r => s + (c r).peak ≤ 11) 7 [false,true] := by
  have hreq : ∀ _r ∈ [false,true], True := fun _ _ => trivial
  have cap : 7 + (Reservation.summarize c [false,true]).peak ≤ 11 := by decide
  fail_if_success
    exact ArenaSeries.Legal.of_reservation (used := id) (inv := fun _ => True)
      (cost := c) (limit := 11) hreq trivial cap (fun _ _ _ _ h => ⟨h, trivial⟩)
  exact ArenaSeries.Legal.of_reservation (used := id) (inv := fun _ => True)
    (cost := c) (limit := 11) hreq trivial (by decide) (fun s r _ _ h => ⟨h, trivial, grow s r⟩)
example : 7 + (Reservation.summarize c [true,false]).retained ≤ 11 ∧
    ¬ (7 + (Reservation.summarize c [true,false]).peak ≤ 11) := by decide
example (h : ∀ r ∈ [true,false], True) : plan.Legal (fun _ _ => True) 7 [true,false] := by
  fail_if_success
    have bad : plan.Legal (fun _ r => r = true) 7 [true,false] := ArenaSeries.Legal.of_mem h
  exact ArenaSeries.Legal.of_mem h
example : True := by
  have retained : 7 + (Reservation.summarize c [true,false]).retained ≤ 11 := by decide
  fail_if_success
    have bad : 7 + (Reservation.summarize c [true,false]).peak ≤ 11 := retained
  exact True.intro
```

Next check whether clients with model-dependent temporary sizes can supply
useful request-only envelopes before introducing a state-indexed summary.

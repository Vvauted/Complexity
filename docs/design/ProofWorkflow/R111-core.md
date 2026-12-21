# R111 Invariants and the final reached iteration

## Interface

Import `Complexity.Language.Verification.LoopInduction`. Use the generated
handler's `run : Exec pg (.while guard body) entry finish control` and
`reached : Along pg P (.while guard body) entry`. The invariant
`I : State Γ → Prop` describes the state **before** each guard. Supply
`init : I entry` and a proof of `LoopInvariant.Step pg P guard body I`.
This abbreviation takes `current check next`, the invariant at `current`,
the true guard's path ending at `check` and the normal body's path from
`check` to `next`. Prove `I next`.

~~~lean
obtain ⟨last, holds, test⟩ := run.loop_normal (I := I) reached init step
~~~

The false guard ends at the actual loop exit. For a returning loop use

~~~lean
obtain ⟨last, check, holds, test, body⟩ :=
  run.loop_returned (I := I) reached init step
~~~

Here the true guard ends at `check`. The body there returns the exact
value and final state. In both cases the guard and body observations
are `PathEvidence`, so the primitive, branch and call rules are available
without constructing execution witnesses. The parameter `I` is implicit.
Use the named argument when initialization alone leaves it ambiguous.

## Derivation

`Along.loop_head` carries the invariant by induction on the existing
reflexive transitive closure of `LoopStep`. The native `Exec` recursor
finds the last guard by extending that prefix only for a true test and
normal body. A returning body supplies the final observation directly.
The common `run.loop_invariant reached init step` result reduces to the
corresponding existential on either successful control. It makes no claim
on a fault. This proof consumes a finite execution and establishes no
termination, machine safety or resource bound on other inputs.

## Application

In [ControlInduction](../../../Examples/Language/ControlInduction.lean),
`depth_of_success` uses the same preservation argument for both generated
handlers. Equality to the entry state suffices here because a successful
body always returns. Following its call and return excludes a normal
iteration once. The proof no longer inverts the loop execution, supplies
reachability witnesses or assembles path evidence. It still follows the
primitive bindings, uses the child's actual equation to invoke the
hypothesis, and proves the arithmetic from positivity of the guard.

## Checks

Private WSL stdin checks passed with only `PathControl` imported for the
generic module, and with that module combined with the revised public
example and its syntax imports. Both specialized theorems inferred `I`
from named initialization and step proofs. The example uses
`(I := Eq _)` with reflexivity for initialization.

* Applying the normal rule to a returned execution, or the return rule to
  a normal execution, failed as expected. The respective positive checks
  recovered the actual false guard, or the true guard and returning body.
* `TotalWP.postcondition` gave contradictions for a returning body offered
  as a normal step and for a guard finishing at a different state.
* In the generated recursive example, supplying the slot equality alone
  failed to prove the child property. Supplying its successful call equation
  as well passed.
* `Along.loop_head`, `Exec.loop_invariant`, both specialized exit theorems,
  both generated induction principles and both application proofs reported
  only `propext`, `Classical.choice` and `Quot.sound`.

After the coordinator built `LoopInduction`, the public example also passed
with its own imports in a fresh WSL stdin check. The two exit checks,
state mismatch checks and axiom checks passed against that compiled module.
The depth example has no repeated normal rounds. The separate multi-round
consumer belongs to the integration checks.

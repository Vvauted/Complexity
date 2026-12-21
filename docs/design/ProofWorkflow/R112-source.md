# R112 Evidence at the actual source call

## Reuse

[CallEvidence](../../../Complexity/Language/Verification/CallEvidence.lean)
records one `Program.eval` success. Its indices retain the slot, arguments,
entry heap, return value and final heap. Project `ce.body` for the actual
returning execution or `ce.total` for the exact callable contract. Given
another proved contract on the same function, `ce.post total input` uses
`FunctionTotal.postcondition` and determinism to recover its facts **at
these results**. This avoids selecting a second witness and reconciling
heaps in the caller. `total.evidence args h input` produces the call and
facts together when the caller starts with the contract.

[CallDescent](../../../Complexity/Language/Verification/CallDescent.lean)
uses `FunctionTotal.of_evidence` to publish a contract from a proof for
every legal entry. `FunctionTotal.verify_evidence fn pre post wf step`
uses the existing `verify_wellFounded` with a mathematical index that
may also select the function. In the step, use

~~~lean
obtain ⟨v, f, child, facts⟩ := ih smaller decrease args h input
~~~

Use `child.success` in the caller equation and `facts` in the mathematical
argument or the next call's domain proof at `f`. The current call still
requires success and its own postcondition. A single successful invocation
does not establish termination on other inputs. No width, capacity,
separation, decrease or resource proof follows from the wrapper.

## Domain control

With arbitrary `pre` and `post`, this check keeps the domain premise visible.

~~~lean
example (ce : CallEvidence pg fn args h v f) (total : FunctionTotal pg fn pre post) :
    pre args h → post args h v f := by
  intro input
  fail_if_success exact ce.post total
  exact ce.post total input
~~~

Private WSL checks also rejected a domain proof for a stale heap, changing
either heap index and using a child without strict decrease. Two successful
calls at the same entry cannot disagree on the final heap, by applying
one call's exact contract to the other. The [recursive copy](../../../Examples/Language/CallDescent.lean)
uses the family constructor with the actual child equation and facts.
Both constructors and the five core projections reported only `propext`,
`Classical.choice` and `Quot.sound`.

## Independent consumers

In [PeakInduction](../../../Examples/Language/PeakInduction.lean) the
partial proof still uses `.induct_eval`. The measured proof uses
`.induct_cert` to apply the source contract at the first child's actual
heap and pass the resulting array observation to the second measurement.
Both calls supply their own exact contracts. The launch obtains success
and the maximum together from the total contract, eliminating a separate
application of the partial theorem after launch. The existing length
induction already has ordinary scalar arguments. Replacing it with an
indexed contract family would require another argument adapter.

[CertifiedFold](../../../Examples/Language/CertifiedFold.lean) checks a
unary derivation. The retained size is independent of the removal count,
so `@dropSize limit` preserves that implicit index even though the source
conclusion cannot infer it. The observer uses the child size certificate
and the accounting hypothesis. The WSL check rejected a missing step,
a missing comparison premise and a field mentioning a child proof.
`Trim.account` depended only on `propext`.

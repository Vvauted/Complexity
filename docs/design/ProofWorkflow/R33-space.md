# R33 cumulative footprint

[Round design](R33.md) assigns this part to heap and frame accounting,
reuse of execution evidence and space bounds (25%, 25% and 10% of the
planning reference respectively). The other priorities are contracts
and costs (20%), control flow (15%) and diagnostics and documentation
(5%). These are planning weights, not measured time.

## Interface and proof effort

Import `Complexity.Computability.Ram.Compiler.Language.Arena.Series.Space`.
Given `run : plan.Run m current rs final steps accesses frames`, write
`B = limit + frames * ABI.frameSize (programControl program)`.

| Evidence | Result |
| --- | --- |
| `run.heapAccesses_below member` | The touched address decodes below B. |
| `run.heapAccesses_card_le` | At most B distinct addresses were touched. |
| `run.seeded_card_le seed` | The union has at most `seed.card + B` words. |
| `run.seeded_card_le_max below` | If every seed address decodes below E, the union has at most `max E B` words. Use `max_eq_right` when E ≤ B. |
| `run.seeded_nil seed` | For no requests the union equals the seed. |

The single-call interface bounds only the current invocation. A caller
would have to split each union, apply the invocation theorem, widen both
intervals to their common frame maximum and count distinct addresses.
One structural induction now does the interval work. A private finite-set
lemma injects words into a natural range via `BitVec.toNat`. No client
induction, private execution adapter or amortization theorem is needed.

Clients still establish the actual run with its launch and safety evidence,
choose all preloaded words to count and justify any tighter seed extent or
numerical bound on frames. A seed may include untouched words. Aliases
and reused scratch or stack locations count once even across requests.
This accounting proves no content preservation or separation. The interval
can include unused addresses. Its frame count measures admitted capacity,
and the final cursor cannot identify transient accesses. Exact observed
depth, peak live objects, input preparation and driver costs remain outside
the claim.

## Verification and follow-up

The sandbox denied WSL access on the first attempt. With escalation,
direct locked WSL `lean -j2` checks passed for `Series.lean` and then
`Series/Space.lean` in the assigned scratch. A separate locked import
reported only `propext`, `Classical.choice` and `Quot.sound` for all five
public results. Lean also checked the counterexample
`seed = {BitVec.ofNat 2 3}` by decision. Its cardinality is at most one
but its address is outside the first word. Thus cardinality alone cannot
supply the extent premise. These are abstract checks. A useful independent
check would combine calls with different frame allowances and a sparse seed
to compare the two estimates on one run.

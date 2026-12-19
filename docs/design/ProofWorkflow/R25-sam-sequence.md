# R25 SAM compiled sequence

## Handoff

Namespace Complexity.Language.Examples.SuffixAutomaton.Bridge.
I own Sequence.lean and Sequence/*.lean. I consume the existing
`Series a last f w cs out next i r` as is. For r25-fib and r25-samjoin,
the empty-state corollary needs only

```lean
(cs : List Bool) :
  ∃ out next i r, Series (Array.replicate (4*(2*cs.length+2)) 0)
    1 2 [] cs out next i r
```

A more general n with cs.length ≤ n, extra final Rows or exact counters
are all fine. Please publish the theorem name and module in the bridge log.
I will not duplicate the reachability argument.

Plan for Series.run and Series.runLinear. Initial xs.Contents, Storage a f n,
32*n+36 < 2^bits, capacity at depth zero, a reusable ArenaRep at a
reservation H ≤ limit. Construct launches internally, track actual final
placement, heap and nextEntry, fixed cursor, return values, state growth,
remaining spare cells and one common address cover. Series.runLinear
specializes last = 1, f = 2, w = [] and uses Series.linear on the same
count indices. No separate price premise. Use corePrice with the public
execute_regions API to avoid assuming compact memory again at each step.
No additional RAM entry needed. Actual prepaid heap and stack can be
separated by a gap. Compact H = cursor is a specialization.

## Checked sequence and preloaded state

The handoff is Bridge.reachable in Representation/Transition.lean.
The final consumer should import
`Examples.Language.SuffixAutomaton.Sequence.Compiled`.
The intended public theorem is
`Complexity.Language.Examples.SuffixAutomaton.Bridge.compiledFromZero`.
The conditional Series interface is available separately via
`Examples.Language.SuffixAutomaton.Sequence`.

* runExtension uses the already measured corePrice and the public
  ArenaExecutionCost.execute_regions. It reuses extend_total through
  run.post on this very result. The price comparison uses the measured
  body count and run.steps_eq. A single execute_space conclusion would
  lose the common address cover and the small arena at nextEntry.
  No new machine interface was needed.
* Invocations.cons is an actual FunctionArenaExecution, with run.value
  equal to the next free ID, xs.Contents on run.heap, Storage.after,
  unchanged cursor, full price bound and run.InRegions H. Its tail
  starts with run.finalPlacement, run.heap and run.nextEntry and uses
  the old fresh ID as last. The instruction index adds run.result.steps,
  the word footprint unions run.heapAccesses with the suffix's union.
  Nil seeds the physical prefix exactly once. Invocations.cover gives
  a common cover even across many calls. No reset of private stack or I/O.
* Series.run supplies one initial storage and arena proof. It derives
  argument ranges, roots and each new launch. It gives total steps ≤
  price 0 0 * length + perChange * (installs + redirects). Series.growth
  proves one or two new IDs per input. Series.runLinear derives the
  change bound via Series.linear on those same indices. This intermediate
  interface still needs each entry represented through Series.cons.
* zeroTable_width derives the preloaded input width from Storage.width's
  numeric threshold. zeroTable_ready restricts the standard high heap
  limit to the initial cursor once. Series.preloaded instantiates the
  fixed input view, heap, placement and initial data state.
* First cache sync found no Execution.olean yet. The locked retry
  succeeded. Sequence passed directly. Preloaded first failed on
  unqualified entry resolving to the loop entry and size_eq simplification
  hiding zeroTable. Explicit qualification and unfolding zeroTable
  repaired the goals. Negative examples reject a missing spare pair
  and a dirty first spare link even in a nonempty sequence.
* Axiom checks for runExtension, Invocations.cover, Series.run, firstExtension,
  Series.runLinear, zeroTable_ready and Series.preloaded reported only
  propext, Classical.choice and Quot.sound.

## Checked public result

The locked WSL invocation of Sequence/Compiled.lean exited zero.
wordBits_fit and compiledFromZero reported only propext, Classical.choice
and Quot.sound. The theorem consumes reachable's exact totals and final
Rows. It ignores the supplied change inequality and obtains that bound
from the same series used for the machine run. The width is the maximum
of the data bit requirement and the bit requirement for the actual code
and a single frame in the high half. For any list cs including the empty
list one can take bits = wordBits cs.length. No assumed reachability,
output invariant, time budget or per-step memory readiness remains.

At length n the theorem bounds actual halted steps by
(price 0 0 + perChange * 3) * n and physical words by
4*(2*n+2) + 1 + ABI.frameSize (programControl SAM.program).
The latter includes null row, all spare rows, cursor metadata and a
single reusable frame. This covers cumulative distinct words, including
the preloaded prefix. It excludes the unused gap below the high stack,
registers, code, host table loading, input delivery and a driver. The
time bound includes the existing loop, initialization, call and halt
for each extension. It is an upper bound. The mathematical tables and
history are proof objects and incur no extra runtime operations.

## Review

Final physical counts, including license headers, comments, statements,
blank lines and both rejection checks, are 184 in Sequence, 85 in
Sequence/Preloaded and 70 in Sequence/Compiled, 339 total. No private
proof wrappers. All diagnostics were removed after the checks. Checked
for declaration conflicts in the SAM example and imported the partner
modules together. No changes to the public library or aggregate imports.

The 25/25/20/15/10/5 reference split gives priority here to fact reuse,
calls and heap evidence. This pass also had to derive the initial width
and aggregate physical footprint. Across both independent structures
the author re-established rootedness from valid observations, unpacked
the halted call and threaded placement, nextEntry, cursor and final heap.
The SAM adapter also projects four generated argument ranges and four
roots, transports the returned cursor into the next arena and rearranges
two counter sums into an affine bound. The logical global invariant,
ID growth, interpretation of the two kinds of updates and the amortized
proof remain problem-specific. Reusable support could compose existing
measured return evidence with InRegions and retained output observations
in one step, then carry the step result into the next invocation while
accumulating the address union and exact steps. Such support should
retain actual premises for initial arena, separation, word fit and
capacity, and fail without them.

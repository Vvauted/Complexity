# R25 · Binary suffix automaton RAM

## Layout and bridge contract

Namespace `Complexity.Language.Examples.SuffixAutomaton`. One online call
`SAM.extend (a : Buffer Nat) (last fresh bit : Nat) : Nat`.
State IDs start at 1 (root), 0 is null and absent. Row s contains
length at 4*s, suffix link at 4*s+1 and transitions at 4*s+2+bit
(bit 0 or 1). Input has zeroed spare rows fresh and fresh+1.
New last is fresh. Return the next free ID (fresh+1 or fresh+2).
Construction starts at last=1, fresh=2 with an all-zero buffer of
4*(2*n+2) cells. Capacity for each extension includes both spare rows.

Set len[fresh]=len[last]+1. Walk p from last, installing missing edges
to fresh along links. On null set link[fresh]=1. At an existing target
q, if len[p]+1=len[q], set link[fresh]=q. Otherwise create clone
fresh+1 with len[p]+1, old link[q] and both outgoing edges of q.
Set links of q and fresh to clone. Starting at the same p, redirect
edges labeled bit targeting q to clone along suffix links until null
or a different target. The execution witness records each install
and redirect separately. Cost target C*(1+installs+redirects),
unchanged arena cursor and fixed frame. Bridge supplies a finite
operational derivation with valid addresses and word ranges, independent
of a proposed budget. No global suffix-language or amortization premise
is used to price one invocation.

## Operational API

Import `Examples.Language.SuffixAutomaton.Machine.Trace`.
`Extension a last f b out next i r` requires a positive last below f,
a binary b, room for 4*(f+2), two unused zero rows, cells below table
size and enough range for the new length. Its last field is
`Walk f b out next (put a (4*f) (len a last+1)) last 0 i r`.
The constructors root, install, direct, split, redirect and done describe
the suffix chain. A split needs space for len[p]+1 as a table value.
`Walk.next_id` bounds state growth. `Walk.positions` recovers bounds
on both mutable IDs. The RAM entry takes this same Extension, a
buffer observation, a launch at depth zero and 4*xs.length+4 < 2^w.
The program uses p=fresh for its first initialization round and target=0
until a split. In the redirect phase target=q. No helper invocations.

Reference priorities are 25% heap/frame, 25% fact reuse, 20% call/cost,
15% control, 10% bounds and 5% diagnostics. This single-function baseline
moves call-composition effort to control and six successive clone writes.

Bridge coordination confirmed. Machine/Trace now uses `arc a p b` throughout. All constructor argument orders unchanged.

## Baseline observations

* `Program.lean`, `SAM.extend`. The first frontend elaboration failed in
  simp at the default recursion depth. Increasing local elaborator depth
  and heartbeat allowance checked the unchanged program. These are tool
  settings, never machine costs. The generated Body contains repeated
  multiplications and increments, including on the clone path. They are
  all part of `Machine/Price.bodyPrice` via `fragment_cost%`.
* `Machine/Table.Seen.copy` needs six actual heap witnesses. The first
  payload bound comes from `Walk.split`, the next three from
  `Seen.bounded` on the pre-copy table and the last two from capacity.
  Each bound must be transported to a new size through the preceding
  stores. The table is one view so no disjoint-object premise is used.
* `Machine/Ready.bodyReady`. A direct arena_ready pass followed by
  repeated read callbacks was interrupted after over four minutes on
  the shared slot, exit 1 with no Lean diagnostic. This is elapsed
  elaboration evidence only. It does not identify which internal rule
  dominated. Follow-up experiments cap time inside the lock.
  `Machine/Checks` factors out case analysis on successful executions
  before instantiating the large generated body. It is extra example
  proof code, not an inferred safety certificate.

## Fact transport and general gaps

* `Machine/Round.pending` carries the table observation, exact remaining
  Walk and the potential i+r+[target=0]. Initialization adds one more
  round. `round` consumes one edge or drops the split allowance. The
  Walk proof supplies the branch decisions and legal positions, so this
  is not an assumption about RAM steps. Splitting once and the ordering
  of the link writes are algorithm-specific. The guard's false exit is
  unreachable. Termination uses the finite derivation without a budget.
* `Machine/Loop.certificate` and `extend_total` share that progress
  with `Execution.measured` using RankedLoop. No reverse inference from
  the final output is used. `Machine/Entry.entry` still manually places
  target before p in the generated local view. The initial local state
  appears again in initial, measured and the two outer bindings in
  corePrice. The returned value and exact table observation come from
  the postcondition on the very execution used to measure the run.
* Whole-body simplification in `round` was interrupted after 85 seconds
  without diagnostics. `SourceRound` specializes seven public TotalWP
  equivalences and exposes their intermediate states. Each primitive
  binding is still counted by hand in the source proof, then replayed
  again in `bodyReady` with separate word proofs. The two wrappers
  `SourceRound` and `Checks` are local adapters, not cost assumptions.
  A general improvement would transport a successful typed path through
  bindings once, retaining the values of reads for a later width proof.
* `Seen.read` uses the live table and room to prove the source read.
  `bodyReady.loaded` recovers the read index and element again with
  getElem_of_read, then applies Seen.small. Width 4*length+4 < 2^w is
  sufficient for a uniform bound on all 4*v+offset computations for
  v below the table size. It is conservative, not a minimal bit width.
  `measured` needs a separate positive-width fact even for the Boolean
  guard result. The first execution check left exactly those two
  ValueFits goals, one per invariant alternative.
* `Price` derives fragment charges without a manual instruction table.
  The structural maximum pays for the most expensive path each round,
  including the split branch even on cheaper rounds. `price_affine` is
  equality of upper bounds, not an assertion of equal running times.
  `execute` uses the real launch, the matching compact prefix arena,
  and execute_space at that prefix. The prefix includes address zero
  and preloaded objects. The sole entry frame is independent of the
  number of changes. A bound on final cursor alone would not prove this.

## Size and scope

Physical lines include headers, comments, theorem statements and blanks.
The proof stages include all local adapters. No public module was changed.

| Stage | Modules | Lines |
| --- | --- | ---: |
| Implementation | Program | 70 |
| Operational specification and ID growth | Trace | 70 |
| Heap facts and generated locals | Table, Entry | 95 |
| Total correctness and progress | SourceRound, Round, Loop | 224 |
| Compiler cost selection | Price | 25 |
| Readiness | Checks, Ready | 185 |
| Measured composition, publication and rejection examples | Execution | 109 |
| Total | | 778 |

The single-call theorem starts with an existing automaton in a preloaded
buffer. It excludes host initialization, driver and loading time. At most
two rows are consumed per call by Walk.next_id. Thus from fresh=2 the
table reservation 4*(2*n+2) covers n calls, with one fixed entry frame.
The physical bound includes all other words of the launch prefix as well.
Consecutive calls need valid launches and the mathematical representation
at each entry. This proof does not establish preservation of the entire
end-position representation from the root, or charge a sequence driver.
The bridge and amortization arguments are separate from the RAM proof.

## Verification

All eleven retained modules passed direct Lean checks with the pinned WSL
scratch, one lean -j2 invocation at a time under the shared lock. The final
Execution and audit checks exited 0. The audit returned exactly
`[propext, Classical.choice, Quot.sound]` separately for `extend_total`,
`price_affine` and `execute`. Removed the scratch probe after recording
these results. Retained rejection examples for a nonbinary symbol and a
dirty outgoing edge of the fresh state. The coordinator owns the aggregate.

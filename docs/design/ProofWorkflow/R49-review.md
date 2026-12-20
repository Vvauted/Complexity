# R49 manual review

## Design and scope

The coordinator owns the tactics, chapter registration and shared builds.
The traversal author checks call sequencing. This review isolates a generated
two-prefix input, read agreement and contents after a store. The
25/25/20/15/10/5 reference prioritizes framing, fact reuse and composition.
This chapter concentrates on facts at a single call boundary.

## Author work

The source syntax rejected grouped binders in the helper. Separate binders
worked. In scratch, `assumption` already accepted the packed pair
`i < j ∧ j ≤ n` for lengths `i + 1` and `j` by definitional equality.
For a caller retaining the stricter `i + 1 < j`, assumption failed.
The checked manual proof paired `Nat.le_of_lt bounds.1` with `bounds.2`.
Matching reads required chaining the reversed first equation with the
second and applying `Except.ok.inj`. The existing `heap_frame` already
handled the separated store alone.

The only private definition is the domain `ordered`. There is no private
proof adapter. The caller still supplies the ordering and size information,
successful reads or a store and the necessary separation. No execution,
termination, word width or budget follows from an input proof.

## Review and validation

The packed input closes with one `ram_call_input` and leaves the sibling
for a separate proof. The read and store goals close directly. Swapping
the lengths, dropping the upper bound, changing the heap without evidence
and dropping separation all fail under `fail_if_success`. Earlier probes
left a function from Unit to the bound or an equality of heaps available.
The tactic succeeded with those facts, so the negative checks now clear
the relevant hypothesis. The manual pair after failure checks that the
whole predicate remains available.

With the public r49-input-focus build, an intentionally incomplete
conjunction printed `could not establish this part of the call input`
and `j ≤ n`. A separate scratch probe still failed on `(i.add 0).succ ≤ j`
when the generated argument was written `i + 1` with `i + 1 < j` available.
The definitionally equal `i.succ` worked. On the subsequent r49-values
build both generated calls passed with the original `i + 1` spelling,
which the final chapter retains. The arithmetic workaround is gone.

The exact chapter passed on both builds under locked WSL `lean -j2` in isolated scratch with
the shared pinned path. A second pass gave the anonymous examples local
names only in scratch for `#print axioms`. The packed input and both read
proofs used `propext` and `Quot.sound`. The manual pair used none.
The store proof also used `Classical.choice`. No shared build was run here.

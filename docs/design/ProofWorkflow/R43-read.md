# R43 study of successful reads at launch

## Scope and baseline

The R43 launch design consumes view validity or contents at the represented
heap. A successful read can be the only observation a caller has. This study
uses an independent scratch program and the existing public interfaces.

The source function reads `old` at `xs[i]`, writes `dst` there if `old == mid`,
and returns `old`. The caller passes the same view, the starting index, the
intermediate link and its successor. The input observations are
`first : h.read xs i = .ok mid` and `second : h.read xs mid = .ok dst`.
All indices, heap, placement, width and offsets are arbitrary. The study
checks the generated argument tuple at the launch boundary. It does not
infer a contract for the update or require that the successor be an index.

## What one read supplies

* `Heap.read_eq_ok_iff.mp loaded` exposes the containing array, lookup,
  extent, legal index and exact cell in one elimination. The first three
  witnesses construct `Buffer.Valid`. For a client needing a whole view,
  `Heap.contents_of_read` gives contents, a legal array index and the cell.
* `Buffer.valid_of_read loaded` and `Heap.read_index_lt_length loaded`
  provide the projections directly. The latter is in `Arena.PathReady`.
  `memory.view_length_lt valid capacity` bounds the descriptor even at a
  nonzero offset. Index legality then implies index fit.
* `memory.read loaded` identifies the target word and bounds its physical
  address and `cellToNat` value. Only `.2.2` is needed for the forwarded
  natural. `HeapRep.read_fits` in `Arena.TotalWalk` gives typed `ValueFits`
  for either cell kind. `HeapFits.read` suffices with scalar ranges alone.
  Neither scalar fit nor a bound on a physical address proves the loaded
  value is a legal index for a subsequent load.

## Independent comparison

The ordinary proof on the generated `Links.shortcut_args xs i mid dst`
checked with the following six lines.

```lean
  refine ⟨capacity, ?_, memory⟩
  have len := memory.view_length_lt (Buffer.valid_of_read first) capacity
  have src := Heap.read_index_lt_length first
  have hop := Heap.read_index_lt_length second
  have val := (memory.read second).2.2
  ram_arguments
```

The second index bound already proves that the intermediate link fits.
No need to extract its scalar range as well. The initial Valid/Contents
tactic accepts the same launch with four supplied observations.

```lean
  ram_launch capacity, memory using [Buffer.valid_of_read first,
    Heap.read_index_lt_length first, Heap.read_index_lt_length second, (memory.read second).2.2]
```

The first scratch attempt preceded publication of `LaunchTactic.olean`.
The separate ordinary baseline and the explicit tactic proof then passed.
With only the first tactic version, omitting the list left four goals for
length, starting index, intermediate link and destination. This is a
concrete reason to project successful reads in the generic tactic. A
private conjunction of length fit, index legality and scalar fit suffices.
No new public lemma or array-specific search is needed.

The approved public example is `Examples/Language/LaunchReads.lean`.
Its explicit version passed a scoped check. One control omits the second
read. Another keeps it at a different heap without a representation there.
Both withhold a proof that the destination fits. A numerical bound obtained
with the prior heap's own representation at the same width remains valid
without claiming the cell still contains the old value.

## Final automatic path

With the published read support, `LaunchReads.launch` uses only
`ram_launch capacity, memory`. The same statement now takes one line
instead of six. Four intermediate facts and two observation imports
disappear with no private adapter. Capacity, the current representation
and both successful reads remain explicit. The caller must still prove
any required source safety, mutation contract and termination separately.

A scratch negative probe unexpectedly succeeded because a section variable
still supplied the current second read to both examples. Inspecting the
context exposed the extra hypothesis. In the public file the second read
is a binder of the positive theorem alone. Removing the destination fit
proof in the first control prevents the bare launch from closing. In the
second control, even explicitly supplying the other heap's raw read with
`using [past]` leaves exactly `dst < 2 ^ w`. The checked guard requires
that goal before applying `(oldMemory.read past).2.2`. No current cell
equality follows from this numerical proof.

The final public file passed the locked scoped Lean check with both
controls. Scratch `#check` confirmed the exact generated arguments and
both reads on the same heap. Scratch `#print axioms` reported only
`propext`, `Classical.choice` and `Quot.sound` for the automatic launch,
the ordinary baseline and the explicit fallback. The initial shared
build covered the fallback version. The coordinator owns the rebuild.

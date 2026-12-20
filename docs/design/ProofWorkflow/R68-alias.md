# R68 Measured Boolean reads through overlapping views

## Scope

I reused R62's `Flags.publish`, `published` and `price` from
`docs/ComplexityDocs/Verification/MeasuredStores.lean` in private scratch.
The aim was to distinguish facts the frame solver needs from facts the
measured continuation needs. The coordinator owns integration. No new
program, helper rule or public proof was added.

## Hit through another descriptor

Import `Complexity.Language.Heap.Automation`. With the original binders
and hypotheses of `price`, the following replaces the call to `published`
and the final step in a direct proof.

```lean
  obtain ⟨finish, written, _⟩ := destination.write_exists inside bit
  arena_return_step +access using [
    (show finish.read src j = .ok bit from by heap_frame using [reader.valid])]
```

Plain `heap_frame` failed on this read with just `reader : src.Contents h b`
in both the source and measured proofs. Supplying `reader.valid` sufficed.
The solver used `valid : j < b.size` and the contents size relation without
a separate conversion to `j < src.length`. The original object and absolute
cell equalities remained in context. The following equivalent ending also
passed after obtaining the write.

```lean
  have rooted := reader.valid
  have loaded : finish.read src j = .ok bit := by heap_frame
  arena_return_step +access
```

The inline form saves the name of the read. It still spells out the
returned heap, view, index and stored value. The R62 proof already packages
the right equations for `arena_return_step +access using [accesses]` when
the caller reuses `published`. There is no benefit to redoing that frame.

For a concrete overlap I imported `Complexity.Language.Buffer.Resize`
and checked a direct `ArenaReturns` proof with `room : 1 + 1 ≤ dst.length`.
The source arguments were `Flags.publish_args dst 1 bit src 0` with
`src := ⟨dst.object, dst.offset + 1, 1⟩`. The observation came from
`destination.slice (offset := 1) (length := 1) room`. Object and absolute
cell equalities were supplied by `rfl`, the reader range by `Nat.zero_lt_one`
and its descriptor fit by arithmetic from room and destination fit.
The inline read at `finish` closed. These descriptors have different
offsets and different local indices on every instance.

## Miss and refusal checks

In a separate proof of the same body with the same object and
`dst.offset + i ≠ src.offset + j`, I retained the write payload fit
and supplied the old read value's fit as well. The following worked
after the same successful write.

```lean
  have old := reader.read valid
  have kept : finish.read src j = .ok b[j] := by heap_frame
  arena_return_step +access
```

The following checks used failure of the indicated proof or full closure
under `fail_if_success solve`.

| Change | Expected and observed result |
| --- | --- |
| Keep the write and initial read only, on either path | `+access` cannot finish |
| Remove object equality, absolute cell equality or reader index bound individually | The hit equation fails under `heap_frame` |
| Request `h.read src j = .ok bit` on the entry heap | The write cannot prove it |
| Offer the old value `b[j]` for the hit through an inline frame | The measured proof does not close |
| Remove destination fit, reader fit or bit fit individually with both equations available | `+access` cannot finish |

## Implications and validation

An opt-in continuation can reuse the existing frame solver on a determined
read. It should expose the reader's validity, try the checked payload or
an earlier loaded value, and demand the exact equation on the returned
heap. Supplying only the contents hypothesis to plain `heap_frame` misses
this hit. A failed attempt should leave the read open. The caller still
owns alias or separation facts, ranges and representation safety.

The original inferred body price remained definitionally
`writeCodeSize + 2 + (readCodeSize + (2 * fieldCount .bool + 2))`
by `rfl`. The shifted example checked this expression directly. Both
retain depth zero and the entry cursor at return. The named and inline
checks exited 0 in isolated WSL slot 2 with the exclusive lock,
`LEAN_NUM_THREADS=1` and `lean -j2`. Scratch `#print axioms` for
`published`, `price` in both variants, `miss` and `shifted` reported
only `propext`, `Classical.choice` and `Quot.sound`.

## Published frame mode

The guide keeps `published`, the original plain `+access` proof and all
its controls. The new `shifted` theorem checks the same `price.val` on
the existing `Flags.publishBody`. A reader starting at `dst.offset + 1`
reads index `j` after the writer stores at `j + 1` in the same object.
The successful path consists of the following two lines.

```lean
  obtain ⟨finish, written, _⟩ := destination.write_exists inside bit
  arena_return_step +access +frame
```

The author supplies the entry contents, both index ranges, object
equality, relative shift, descriptor widths and payload fit. The proof
discards updated contents. It supplies no post-store observation,
validity projection, absolute cell equation or machine coordinates.
The driver uses the actual returned heap. No private adapter was needed.

Plain `+access` could not finish from the write alone. Clearing the
shift and supplying `using [reader.read valid]` still prevented closure.
Removing object equality, reader range, reader width or payload fit
individually also prevented full closure. These guards test completion
of the measured proof. They make no claim that each missing fact is
logically independent of all remaining hypotheses.

The full chapter passed against the published r66-68-first modules in
private WSL slot 2 with the same lock and settings. The existing price
identity still closed by `rfl`. Scratch `#print axioms` for `published`,
`price` and the guide's `shifted` reported only `propext`,
`Classical.choice` and `Quot.sound`. The Windows guide matched the
checked file after removing the scratch axiom commands and normalizing
line endings. This test covers a single write.

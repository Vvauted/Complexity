# R54 manual checks

## Design

Follow one cell through a read, a successor range check and a write
after a helper. Test the residual goals directly with the public
`RealizationSafety` import. Leave the two complete program migrations
to their owners. The chapter uses anonymous examples and no local proof
adapters. It needs no example modules or custom automation.

## Results

The chapter passed without warnings in isolated WSL scratch
`agents/r54-manual` on the public pinned path. All checks used the
exclusive slot 1 lock, `LEAN_NUM_THREADS=1` and `lean -j2`.
A scratch copy named the late successor proof for `#print axioms`.
It and `Buffer.Contents.read` reported `propext`, `Classical.choice` and
`Quot.sound`. `Heap.write_exists_of_read` reported `propext` and `Quot.sound`.

- A current read and the selected instance of an array range family
  supplied the read witness. The read alone failed without its range.
- After `loaded : heap.read xs i = .ok value`, with a current contents
  observation `seen`, index proof `inside` and `a[i] + 1 < 2 ^ w`,
  `ram_source_safe using [seen.read inside]` proved `value + 1 < 2 ^ w`.
  An independent scratch check introduced `have observed := seen.read inside`
  after `loaded` and called `Tactic.closeBranchGuard` directly. It also
  succeeded. No explicit equality of the results was needed.
- Removing the matching read left three near matches differing in heap,
  view or index respectively. Even together with the fresh value's own
  range and the known successor range they failed. Removing only the
  successor range also failed. A separate intentional scratch error
  kept `earlier.read xs i = .ok value`, `value < 2 ^ w`, the current
  contents at `heap`, index proof and current successor bound. The late
  current read left exactly `value + 1 < 2 ^ w` in the diagnostic.
- The original read justified a write using the heap equality from a
  packed return condition. Keeping the numerical result equation alone
  failed. Write success leaves the stored word range as a separate check.
- Positive width sufficed for one and a Boolean encoding. Without evidence
  for one, both the literal and a conjunction with a provable first part
  failed. Direct `fail_if_success` checks detect partial progress too.
  An undetermined numerical witness and an unsupported proposition with
  no evidence were rejected.

## Probe corrections and limits

The first arbitrary proposition probe supplied `prove : Unit → P`.
The existing `ram_call_input` also proved `P` from it. The rejection
check therefore clears that evidence locally. The first witness probe
used an anonymous placeholder that failed before the tactic ran.
Named witness and range goals now test the unresolved range first and
then let the author choose zero. Hypotheses used solely in rejection
checks are marked explicitly with leading underscores.

Authors still supply the current observation, valid index, successor
headroom and any heap transport. The chapter makes no claim of totality,
execution, cost or automatic frame discovery. Registration and shared
builds are separate.

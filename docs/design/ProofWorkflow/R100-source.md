# R100 Recover the effect of a guarded store

## Client and proof boundary

The guide uses the existing `Examples.Language.GuardedWrite` program. Its
forward theorem takes contents and a legal index. The inverse question
starts with just a successful surface equation at two arbitrary endpoints.
`effectOfReturn` recovers an entry array satisfying the original `effect`,
including the minimum, the updated view and a frame outside the absolute
destination. There is no compiler import, second program or private
inversion rule.

`source_trace success` supplies the successful entry read on both paths.
The true case returns the loaded value with `h = finish`. The false case
returns the replacement and links the exact write successor to `finish`.
`subst out finish` uses those endpoint equalities without naming the
successor or reconstructing locals. The author still extracts the array
and index from `Heap.contents_of_read`, converts the false Boolean test
with `of_decide_eq_false`, chooses the minimum lemma and applies
`Buffer.CellUpdate.unchanged` or `Buffer.CellUpdate.of_write`. The two
endpoint arguments were checked separately in scratch and inlined in the
guide.

## Checks

* `returnedEarly` starts from `TotalWP.of_eval_at success`. The store
  returns exactly the replacement, so `out < replacement` excludes it.
  An initial `omega` attempt saw the inequality alone. Applying
  `strict.ne'` directly to the returned equality succeeded.
* Clearing the strict inequality and trying to identify the heaps in
  both cases failed unguarded on `h = finish`. The store branch only
  supplied `storedHeap = finish` and a successful write to that heap.
  Conversely `changed` proves `finish ≠ h` for a replacement strictly
  below the entry read by comparing the recovered final read with the
  original one.
* An unguarded fault produced `a fault is not a successful invocation`.
  Both refusals are retained with `fail_if_success`. Neither depended on
  resource limits.

The unchanged guide passed in private WSL slot 2 under the exclusive lock
with the pinned public imports, `LEAN_NUM_THREADS=1` and `lean -j2`.
Scratch `#print axioms` on `effectOfReturn`, `returnedEarly`, `changed`
and `fault` reported only `propext`, `Classical.choice` and `Quot.sound`.
The proof concerns one successful source invocation. It establishes no
termination claim for other inputs, word bound or execution price.

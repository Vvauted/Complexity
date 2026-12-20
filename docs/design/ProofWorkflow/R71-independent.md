# R71 A common observation for the trailing run

## Design and result

The independent slot tested `Examples.Language.WorkDepth` on arbitrary
arrays, keys and prefixes. The coordinator owns any general interface.
This probe addresses shared evidence and control flow in the standing
25/25/20/15/10/5 plan. No public Lean changes are needed for this scan.

Lean's generated `run.induct_unfolding values key` already indexes the
motive by prefix length and result. It gives `motive 0 0`, a hit with
`motive i (run values key i)` proving the parent at `run values key i + 1`,
and a miss with result zero and no child. Both clients use this once.
Neither needs another unfolding of `run` or a separate progress theorem.
The hit result pays for the child, and the prefix decreases from
`i + 1` to `i`. The source proof still unfolds the program with
`count_eq`. The resource proof consumes the compiled body.

## Smallest shared fact tested

The useful common observation connects the two descriptions of the
loaded value at the actual heap. This private lemma passed.

```lean
private theorem cell {values : Array Nat} {i : Nat} {xs : Buffer .nat} {heap : Heap}
    (seen : xs.Contents heap values) (hi : i < values.size) :
    ∃ v, heap.read xs i = .ok v ∧ values[i]? = some v := by
  exact ⟨_, seen.read hi, Array.getElem?_eq_getElem hi⟩
```

In both nonempty cases of both proofs I used the same lines.

```lean
obtain ⟨v, read, cmp⟩ := cell (i := i) seen fits
simp only [cmp, Option.some.injEq] at guard
```

This yields `v = key` or its negation at the relevant input. The source
proof rewrites `count_eq`, simplifies with `source_eval`, `Nat.sub_eq`,
`read` and `guard`, and uses `ih (Nat.le_of_succ_le fits)` on a hit.
The resource proof introduces the actual arguments, substitutes the key
and length equalities, and unpacks `seen` and `fits` as before.
`ram_source_bounds +local simp [core]` closes both nonempty cases from
the local evidence. No extra input tactic was needed.

The helper packages `seen.read` and the array lookup lemma. The authors
still unpack its result and normalize the comparison in each client.
The original direct proofs already perform these operations with ordinary
Lean. For a single scan, keeping the generated principle and direct
proofs is reasonable. If this observation recurs, the existential form
also avoids exposing the compiled representation of the key.

## Alternatives and costs to the author

* A paired observation with a fixed target and an iff for the comparison
  worked in the source proof. In the resource proof `rw` could not find
  `some target` under the generated environment projection. Quantifying
  the iff over every target let `rw [cmp] at guard` match. The hit still
  left `i.succ - 1 = i ∧ xs.Contents heap values ∧ i.succ - 1 ≤ values.size`.
  The tested repair was `change i < values.size at fits` before the
  structural step. The existential version avoided that repair.
* A private eliminator `scan` over the same two-argument motive also
  passed. It delegates to `run.induct_unfolding` and explicitly states
  empty, hit and stop handlers. The hit handler receives a function from
  any current `xs.Contents h values` and `i < values.size` to
  `h.read xs i = .ok key`, plus the original child hypothesis. The stop
  handler receives the corresponding function returning
  `∃ v, h.read xs i = .ok v ∧ v ≠ key`. Both clients instantiate these
  functions with `load seen fits`. This removes guard conversion from the
  clients. The adapter itself declares both observation functions,
  converts the optional lookup in each branch and transports the hit
  read to the key. It also repeats the mathematical case signatures.
  I would keep this private experiment out of the library.

All variants preserve the source equality returning the actual run and
the entry heap, with only contents and prefix fit as premises. No price
or word width enters source evaluation. The independent resource result
uses the unchanged `input values key len`, work `core (run values key len) + 2`
and depth `run values key len`. Neither result is derived from the other.

## Controls and verification

On the hit, clearing the child certificate prevented full closure.
On the stop, clearing the inequality alone prevented selection. Clearing
the current read alone also prevented closure in the first adapter check.
For the final wrong-heap control I cleared the current read, used
`seen.write_exists (index := i) fits v` and `Heap.read_write written`
to supply a genuine read of the same value at the same view and index
on the returned heap. That read could not stand in for the entry read.
These controls used `fail_if_success solve` around the structural pass.

Private WSL `Suffix.lean` imported the pinned `Examples.Language.WorkDepth`
and `LocalBounds` modules. The final check with the exclusive slot 2
lock, `LEAN_NUM_THREADS=1` and `lean -j2` exited 0. Scratch
`#print axioms` for `cell`, `sourceCell`, `resourceCell`, `observe`,
`source`, `resources`, `scan`, `sourceScan` and `boundScan` reported
only `propext`, `Classical.choice` and `Quot.sound`.

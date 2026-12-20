# R74 Boolean source reads

Checked the private controls and full [SourcePath guide](../../ComplexityDocs/Verification/SourcePath.lean) against pinned `r74-indexed` in WSL slot 1 with `LEAN_NUM_THREADS=1` and `lean -j2`. Both final checks passed without warnings. Scratch `#print axioms` on all five guide proofs reported only `propext`, `Quot.sound` and, except for `direct`, `Classical.choice`.

* Store false over true and stop at the read on the resulting heap. Try the old snapshot and a different view separately, then use `Contents.write` to supply the current snapshot. Check both the flag and the returned heap.
* Remove the bound on a separate arbitrary index with only contents in scope. The store case cannot establish independence because a successful write supplies its own bound. Test the selected rule separately with contents and the bound removed.
* Distinguish a named Boolean, a function application and array lookup by reflexivity. Check direct evidence before a selected rule, then selected evidence before contents.
* Withhold contents after proving a rule with a free fallback on the result side and another requiring an unavailable proposition. Each must stop at the first read. Retry both followed by the explicitly specialized fallback.

The first private proof of the contents postcondition left `Atom.eval … = a.getInternal i hi` after simplifying `Array.getD`. Reflexivity closed that conversion. The guide uses `2 + i ≤ a.size` for the read at `i + 1` because `i + 2 ≤ a.size` would already match by reduction. Direct assumption fails on the revised bound and the selected rule succeeds. No dispatcher failure observed.

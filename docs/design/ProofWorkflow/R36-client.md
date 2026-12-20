# R36 independent client

## Frozen case before replay

Prove a strict range on a successful natural load after two successful stores.
Use an entry snapshot carrying an actual array, contents and element bounds,
a proposition recording the first write and its bound, and a named conjunction
for the last write and load. The first store may overlap the input. The last
store is unconstrained in value but its view is disjoint from the input.
Keep both intermediate endpoints and all views and indices arbitrary.

Use ordinary constructor elimination and `read_bound` as control. Replay with
the three bundles selected together. Drop separation alone, then drop the
first value bound alone while retaining the first write. Require both searches
to fail. No helper theorems, special bounds or assumptions about object identity.

## Checked control

The independent module is [SelectedEvidence](../../../Examples/Language/SelectedEvidence.lean).
Lines 20–23, 26–28 and 31–32 define the three inputs (nine code lines).
The full proof body at line 39 is

```lean
  cases entry; cases patch; cases tail; read_bound
```

One physical line, three manual eliminations naming three locals, zero
explicit field projections, zero tactic hint arguments, one range search,
zero residual goals and zero private adapters. Elimination exposes six proofs
and the array and consumes the bundles. Separation is already local.
The author supplies the array correspondence and pointwise bound, both write
equations, the replacement bound, the successful load and log separation.
Search handles the possible hit and the known miss. This proves a conditional
range, not that either access succeeds or that a compiled budget holds.

Lines 42–48 withhold `log.Disjoint xs` until after trying the full body on
`v < limit`. Lines 51–57 replace `patch` with its write equation alone and
withhold `x < limit`, trying `cases entry; cases tail; read_bound`.
Both attempts are guarded with `fail_if_success`. Each identical script
succeeds after introducing just the missing premise. Removing the guards
and dedenting their contents gave the complete expected failures below.

```text
Examples/Language/SelectedEvidence.lean:45:42: error: read_bound needs a matching successful read, a prior bound and evidence for each intervening store
Examples/Language/SelectedEvidence.lean:53:29: error: read_bound needs a matching successful read, a prior bound and evidence for each intervening store
```

No positive proof failed. The first guarded checks ended in True and produced
unused-variable warnings for entry, patch, tail and entry, written, tail, sep
respectively. The paired successes above remove these warnings. The initial
sync repeated the directory change already made in PowerShell, so rsync failed
before Lean ran. Using one directory change fixed it. Restored guards and
rechecked in the assigned WSL cache under the shared lock with one direct
`lean -j2` and `LEAN_NUM_THREADS=1`. Clean result including independent audit

```text
'SelectedEvidence.loaded_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Frozen replay with driver36a

Synced the frozen .lake cache into the assigned scratch. Added the focused
import `Complexity.Language.Tactic.Observations`, shifting the baseline
references above down one line. Changed only the five tactic lines.
The theorem and the two separation checks use

```lean
  with_observations [entry, patch, tail] => read_bound
```

Both replacement-bound checks use

```lean
  with_observations [entry, tail] => read_bound
```

| Count | Baseline | Replay |
| --- | ---: | ---: |
| Theorem body lines | 1 | 1 |
| Theorem characters excluding indentation | 48 | 52 |
| Manual eliminations in theorem | 3 | 0 |
| Hint expressions in theorem | 0 | 3 |
| Manual eliminations across all five attempts | 13 | 0 |
| Hint expressions across all five attempts | 0 | 13 |
| Explicit field projections, private adapters, residual positive goals | 0 | 0 |

The first guarded replay passed without tuning. Removing only the guards
and dedenting as before produced these complete first failures in order
(missing separation, missing replacement bound).

```text
Examples/Language/SelectedEvidence.lean:46:46: error: read_bound needs a matching successful read, a prior bound and evidence for each intervening store
Examples/Language/SelectedEvidence.lean:54:39: error: read_bound needs a matching successful read, a prior bound and evidence for each intervening store
```

Restored guards and reran the locked WSL check. Both paired successes and
the theorem passed without warnings. The independent audit again printed

```text
'SelectedEvidence.loaded_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The three selected names replace three constructor eliminations. This saves
no proof lines or author-supplied premises and adds one import. Both errors
still give the same general diagnostic. The proof ends at the range search,
so it does not measure a later use of the retained records. A useful next
case would pass the same snapshot to a subsequent call after proving a range.
This exercise targets evidence reuse and heap facts within the
25/25/20/15/10/5 planning reference.

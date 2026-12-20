# R37 historical replay of SegmentBeats layer

## Scope and procedure

Use the existing private R32History/First.lean from the seven-call
attempt. The sole change is `arena_call +guards using` at the first call
(route). Preserve the route simp, all branch proofs, two recursive rfl
sweeps, all seven measured runs and total specifications, and the price
hole. No new assumptions, annotations or changes to the controller.
Use the original archived definition under a different name for the
price check only. Generate the following files in the private scratch
after syncing the frozen driver37a cache.

```python
from pathlib import Path

old = Path("R32History")
out = Path("R37History")
out.mkdir(exist_ok=True)
first = (old / "First.lean").read_bytes()
original = (old / "Original.lean").read_bytes()
assert first.count(b"arena_call using ") == 7
guarded = first.replace(b"arena_call using ", b"arena_call +guards using ", 1)
assert guarded.replace(b" +guards", b"") == first
end = b"end Complexity.Language.Examples.SegmentBeats\n"
assert guarded.endswith(end) and original.endswith(end)
archive = original[original.index(b"set_option maxHeartbeats"):-len(end)]
audit = guarded[:-len(end)] + archive.replace(b"def layer ", b"def archivedLayer ", 1)
audit += b"""
theorem pricePreserved (lhs rhs : Nat) :
    (layer lhs rhs).val = (archivedLayer lhs rhs).val := rfl
#print axioms layer
#print axioms archivedLayer
#print axioms pricePreserved
""" + end
for name, content in [("Guarded", guarded), ("Compare", audit)]:
    path = out / (name + ".lean")
    if not path.exists():
        path.write_bytes(content)
    assert path.read_bytes() == content
```

## First run and control

Ran direct Lean in the private WSL scratch with LEAN_NUM_THREADS=1 and
the pinned LEAN_PATH from Lake. Each run took the second lock separately.

```sh
flock "$HOME/.complexity-loop-second.lock" lean -j2 R37History/Guarded.lean
flock "$HOME/.complexity-loop-second.lock" lean -j2 R37History/Compare.lean
flock "$HOME/.complexity-loop-second.lock" lean -j2 R32History/First.lean
```

Guarded passed on the first attempt. The byte comparison and a zero-context
diff showed only the insertion of ` +guards` on line 65. All seven calls
transferred. There were no residual goals, retries, new proof helpers,
price annotations or client adapters. Compare also passed on its first
run. For arbitrary lhs and rhs the inferred price equals the archived
price by rfl. The three axiom reports for layer, archivedLayer and
pricePreserved each contained only propext, Classical.choice and Quot.sound.

On the same driver37a cache, the unchanged First control reproduced all
four old failures. Omega failed in skip at 68:40 and cut at 70:37.
Assumption failed at 78:20 and 78:36 for the two descend tests
`action lo hi ql qr cap x a ≠ 0` and `… ≠ 1`. With the flag, the same
proof consumes both positive and negative branch evidence.

## Author work

Count physical proof lines from intro through the closing return and
outer tactic commands as in R32. Each bullet's tactic and each all_goals
sweep counts once. Exclude wrapped lines from command totals, nested by
proofs, imports and the comparison harness.

| Proof | Lines | Commands | Calls using arena_call | Result |
| --- | ---: | ---: | ---: | --- |
| Archived Original | 50 | 46 | 0 | Passed |
| R32 Six with original route | 44 | 40 | 6 | Passed on R32 |
| First on driver37a | 42 | 38 | 7 | Four failures |
| Guarded on driver37a | 42 | 38 | 7 | Passed |

Relative to the working six-call replay, the route now omits the explicit
result/heap rintro and arena_return_step. Six other command savings already
came from R32. Relative to First the flag adds no commands. The existing
route simp, branch arithmetic, reads, Fits projections, Children witnesses,
linked heaps, depth and width facts, midpoint unfolding, both recursive
rfl sweeps and all callee evidence remain. Their necessity was not tested.
The check establishes price preservation for this layer. It supplies no
new algorithmic bound. Codex performed this replay.

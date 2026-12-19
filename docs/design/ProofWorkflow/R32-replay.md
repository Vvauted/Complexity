# R32 historical replay of SegmentBeats layer

The independent boundary client was already frozen. This separate replay
uses the archived Layer.lean with the frozen driver32a cache. The first
pass replaces all seven invocations and removes exactly their explicit
continuation handling. Keep both recursive rfl sweeps and route simp.

## Scratch generator

Run the Python block from the private scratch root after copying the
archive source and this log. Existing snapshots are checked before reuse.

```python
from pathlib import Path
src = Path("Examples/Language/SegmentBeats/Machine/Layer.lean").read_text()
root = Path("R32History")
root.mkdir(exist_ok=True)
def keep(name, text):
    path = root / (name + ".lean")
    if path.exists():
        assert path.read_text() == text
    else:
        path.write_text(text)
keep("Original", src)
driver = "import Complexity.Computability.Ram.Compiler.Language.Arena.Measured.FramedCall\n"
def replay(sites):
    out = []
    n = 0
    for line in src.splitlines(keepends=True):
        if "arena_invoke using" in line:
            n += 1
            if n in sites:
                line = line.replace("arena_invoke using", "arena_call using")
        if n in sites:
            if line.strip().startswith(("rintro ", "arena_return_step")):
                continue
            if "exact fun _ _ _ fits => ArenaReturns.ret fits" in line:
                if "⟩" in line:
                    out[-1] = out[-1].rstrip() + "⟩\n"
                continue
        out.append(line)
    assert n == 7
    return driver + "".join(out)
first = replay(range(1, 8))
keep("First", first)
six = replay(range(2, 8))
keep("Six", six)
end = "end Complexity.Language.Examples.SegmentBeats"
original = src[src.index("set_option maxHeartbeats"):src.index(end)]
def audit(body):
    return body[:body.index(end)] + original.replace("def layer ", "def archivedLayer ") + """
theorem pricePreserved (lhs rhs : Nat) :
    (layer lhs rhs).val = (archivedLayer lhs rhs).val := rfl
#print axioms layer
#print axioms archivedLayer
#print axioms pricePreserved
""" + end + "\n"
keep("Compare", audit(six))
```

## Results

Saved Original.lean and First.lean before the first Lean run under
`~/complexity-loop-night/agents/r32-guard/R32History`. Original compiled
unchanged. First failed at 68:40 and 70:37 (omega in skip and cut), then
78:20 and 78:36 (assumption for the two negative action tests in descend).
The route result was substituted. Branch evidence still contained
Prim.eq evaluation and generated State.cons locals. The retained
decide_eq_false_iff_not simp did not expose the required action tests.
This is a failure to reuse the branch proof after resuming at effects.
It does not disprove the route specification.

Second pass retained the original route invocation, rintro,
arena_return_step and simp. Six.lean is the candidate. Compare.lean
checks that candidate with the original definition appended under a
fresh name for comparison. All six remaining replacements passed together.
No driver changes or private proof adapters. Stopped at that measured
fallback. Seven transfers with extra normalization remain unverified.

Count one outer tactic per command, including bullet contents and each
all_goals sweep once. Exclude line wraps, nested by proofs, declarations
and audit commands. The call columns below include route simp and both
recursive rfl sweeps.

| Site | Original | First (failed) | Checked | Work eliminated in checked proof |
| --- | ---: | ---: | ---: | --- |
| route | 4 | 2 | 4 | None |
| cut lower | 2 | 1 | 1 | Return from result range |
| left and right lower | 4 | 2 | 2 | Two result and heap substitutions |
| left and right chmin | 6 | 4 | 4 | Two result and heap substitutions with range introductions |
| pull | 2 | 1 | 1 | Return from result range |
| Call subtotal | 18 | 10 | 12 | Six commands |
| Entire layer | 46 | 38 | 40 | Same 28 other commands |

The two recursive `all_goals try rfl` commands were retained. Their
necessity was not tested. Authors still supply every execution and total
specification, reads, Fits projections, branch witnesses, width and index
arithmetic, midpoint unfolding and the Children package with linked heaps,
depth and symbolic child runs. No original frame proof disappeared.
The gain here is automated continuation handling. A useful next check
is normalization of branch observations when stopping at a read or call.

## Checks

Ran First, Original and Compare individually in that order with pinned
LEAN_PATH, LEAN_NUM_THREADS=1 and the following command for each name.

```sh
flock "$HOME/.complexity-loop-second.lock" lean -j2 -o "R32History/$name.olean" "R32History/$name.lean"
```

Compare passed with the unchanged layer signature, program, input evidence,
inferred price hole and original heartbeat limit. The arbitrary lhs and rhs
price equality closed by rfl. This checks definitional equality of the
inferred envelopes, without asserting minimality. The three #print axioms
results for layer, archivedLayer and pricePreserved each contained only
propext, Classical.choice and Quot.sound. Codex performed this replay.

## B regression

After syncing driver32b's .lake into the private WSL scratch, ran the
existing R32History files unchanged under the same lock with lean -j2.
Compare.lean passed with six replacements and the original route.
pricePreserved still closed by rfl for arbitrary lhs and rhs. All three
axiom reports again listed only propext, Classical.choice and Quot.sound.

First.lean with all seven replacements still failed on route branch
evidence. Omega failed at 68:40 and 70:37. The descend assumptions still
lacked the simplified action inequalities on line 78. No edits or retries.

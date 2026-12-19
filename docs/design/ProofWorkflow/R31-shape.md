# R31 dependency depth baseline

## Fixed design

Dependency author only. The coordinator owns any driver changes. Use the cached
R29 C `arena_path` first. Preserve the generator, cases and tactic strategy for
replay. No proof budget changes. This targets evidence reuse and control within
the round's 25/25/20/15/10/5 planning reference.

Sum alternating natural inputs in postorder. Every intermediate feeds the result.
For n leaves each pair has n−1 additions, n−1 nested bindings, one return, two
arguments and the same headroom fact. Splitting in half gives depth log₂ n,
peeling the last leaf gives depth n−1. Lexical lookup distances and operand
shapes can change with dependency edges. This is not a timing model.
The negative example deliberately lacks final headroom. Expect ordinary
unsolved arithmetic, never count an exception as rejection.

## Exact generator

```python
import sys
case, driver = sys.argv[1:]
negative = case == "missing"
n = 4 if negative else int(case[1:])
print("""import Complexity.Language.Syntax
import Complexity.Computability.Ram.Compiler.Language.Arena.PathTactic
import Mathlib.Util.CountHeartbeats

namespace Complexity.Language.Dependency
open Ram.LanguageCompiler

source_program ReducePair where
  def combine (x : Nat) (y : Nat) : Nat := do""")
nodes = []
def emit(xs):
    if len(xs) == 1:
        return xs[0]
    k = len(xs)//2 if case.startswith("B") else len(xs)-1
    a, b = emit(xs[:k]), emit(xs[k:])
    v = "s" + str(len(nodes))
    nodes.append(v)
    print(f"    let {v} := {a} + {b}")
    return v
root = emit(["x", "y"] * (n//2))
print("    return", root)
print("example" if negative else "theorem combine_ready")
print("""    {w limit depth cursor x y : Nat} {heap : Heap}
    {finish : State [.nat, .nat]} {out : Nat}""")
bound = "x + y + x" if negative else f"{n//2} * (x + y)"
print(f"    (room : {bound} < 2 ^ w)")
print("""    (run : Exec ReducePair.program ReducePair.combineBody
      ⟨ReducePair.combine_args x y, heap⟩ finish (.returned out)) :
    ArenaReady run w limit depth cursor cursor := by""")
print("  #count_heartbeats", driver)
if not negative:
    print("#print axioms combine_ready")
print("end Complexity.Language.Dependency")
```

Run from the standalone library in WSL. Use a fresh Lean process per case.
Time inside the lock includes imports, frontend and reporting. The tactic form
of `#count_heartbeats` reports raw units for the pass only.

```bash
set -eu
f=docs/design/ProofWorkflow/R31-shape.md
dst="$HOME/complexity-loop-night/agents/r31-shape"
rsync -aR "$f" "$dst/"
cd "$dst"
export LEAN_NUM_THREADS=1 LEAN_PATH="$(lake env printenv LEAN_PATH)"
sed -n '/^```python$/,/^```$/p' "$f" | sed '1d;$d' > Shape.py
for c in B4 L4 B8 L8 B16 L16 missing; do
  echo "$c"
  python3 Shape.py "$c" arena_path > Shape.lean
  flock "$HOME/.complexity-loop-build.lock" /usr/bin/time -f '%e s' lean -j2 --stdin < Shape.lean || echo "status $?"
done
```

## Engineering log

The first generator used `def combine (x y : Nat)`. All seven inputs
failed parsing at line 9 column 16 (expected `:`) before a usable program
existed. Only the binder spelling changed to the individually typed arguments
above. No proof, size, operand, assumption or setting was tuned. Baseline
completed before syncing the frozen cache. Here is the follow-on shell block
including separate unmeasured phase checks on B4.

```bash
set -eu
cd "$HOME/complexity-loop-night/agents/r31-shape"
export LEAN_NUM_THREADS=1 LEAN_PATH="$(lake env printenv LEAN_PATH)"
diagnose() {
  python3 Shape.py B4 "$1" > Shape.lean
  flock "$HOME/.complexity-loop-build.lock" lean -j2 -Dtrace.Complexity.arenaPath=true --stdin < Shape.lean > shape-trace.txt
  grep -c 'binding ticks=' shape-trace.txt || true
  head -6 shape-trace.txt
}
diagnose arena_path
rsync -a "$HOME/complexity-loop-night/driver31a/.lake/" .lake/
export LEAN_NUM_THREADS=1 LEAN_PATH="$(lake env printenv LEAN_PATH)"
for c in B4 L4 B8 L8 B16 L16 missing; do
  echo "$c"
  python3 Shape.py "$c" "arena_path +reduceBindings" > Shape.lean
  flock "$HOME/.complexity-loop-build.lock" /usr/bin/time -f '%e s' lean -j2 --stdin < Shape.lean || echo "status $?"
done
diagnose "arena_path +reduceBindings"
```

| Case | Depth | R29 C raw | Seconds | 31a raw | Seconds |
| --- | ---: | ---: | ---: | ---: | ---: |
| B4 | 2 | 3062085 | 3.18 | 2719975 | 4.19 |
| L4 | 3 | 2887170 | 2.75 | 2711890 | 2.74 |
| B8 | 3 | 6909728 | 4.17 | 5531306 | 2.93 |
| L8 | 7 | 6127889 | 4.78 | 5542597 | 8.52 |
| B16 | 4 | 17744102 | 6.68 | 11979743 | 5.68 |
| L16 | 15 | 14557588 | 8.89 | 12236445 | 5.77 |
| missing (L4) | 3 | 2246642 | 4.08 | 1738955 | 3.49 |

Both passes closed all six positive proofs with only `[propext, Quot.sound]`
reported by each axiom check. Neither reached a recursion limit or timed out.
Both negative runs exited 1 with ordinary unsolved goals at
`ready.ready.ready.fits.right.right` and `ready.ready.ready.ready.fits`.
Each required `x + y + x + y < 2 ^ w` given `x + y + x < 2 ^ w`.
Indeed w = 2 and x = y = 1 exhaust the word at the last addition.
The B4 trace contained zero baseline and four frozen `binding` phase lines.

Raw work fell in every case. At 16 leaves the decrease was 32.5% balanced
and 15.9% left-associated. The shallower tree cost more raw work on C.
Depth alone cannot explain this family. Single wall times varied in both
directions. Neither pass required author-supplied intermediate word facts
or private proof adapters. Authors still supply headroom and a successful
execution. This checks fixed-cursor readiness only. A useful next control
would vary lookup distances by changing the evaluation order of independent
subtrees while preserving the dependency tree.

Generated and checked with Codex assistance.

## Guide regression after the frozen runs

Added one section to `docs/ComplexityDocs/Verification/PathReady.lean`.
`twiceSumReady` uses `arena_path +reduceBindings` on two primitive bindings
with a shared operand. Clearing `room` prevents complete discharge. With the
bound delayed behind `Unit →`, two explicit `guard_target` checks require
`x + y + (x + y) < 2 ^ w` at addition and return before applying `room ()`.
The author still supplies a successful execution and the range evidence.
The guide explains optional setup cost and preservation of the heap and
program. No existing example or frozen measurement changed.

The complete guide passed with exit 0 in the driver31a scratch. Reproduce
from the library root after the cache sync above.

```bash
set -eu
f=docs/ComplexityDocs/Verification/PathReady.lean
dst="$HOME/complexity-loop-night/agents/r31-shape"
rsync -aR "$f" "$dst/"
cd "$dst"
export LEAN_NUM_THREADS=1 LEAN_PATH="$(lake env printenv LEAN_PATH)"
mkdir -p .lake/build/lib/lean/ComplexityDocs/Verification
flock "$HOME/.complexity-loop-build.lock" lean -j2 \
  -o .lake/build/lib/lean/ComplexityDocs/Verification/PathReady.olean "$f"
```

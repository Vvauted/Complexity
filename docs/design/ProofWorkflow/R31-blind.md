# R31 independent replay — unpacking a weighted record

Frozen after driver handoff, before loading its cache. Use the typed source
interface directly. Pack ((x,y),z), recover the factors from the inner pair,
then reach back past the product for the outer payload. Test the last addition
separately with its bound withheld until after inspection. At width 2,
x = 1, y = 3, z = 1 fit and their product fits but the sum does not.
The control must expose a real obligation. An exception is a failure.
Use the same trace and default limits throughout.

```lean
import Complexity.Computability.Ram.Compiler.Language.Arena.PathTactic

open Complexity.Language Ram.LanguageCompiler
namespace RecordReplay

variable {s : List Signature} {p : Program s}
  {w limit depth cursor x y z : Nat} {h : Heap}

def unpack (x y z : Nat) : Stmt s [] .nat :=
  .letPrim (.pair (.nat x) (.nat y)) <|
  .letPrim (.pair (.var .here) (.nat z)) <|
  .letPrim (.fst (.var .here)) <|
  .letPrim (.fst (.var .here)) <|
  .letPrim (.snd (.var (.there .here))) <|
  .letPrim (.mul (.var (.there .here)) (.var .here)) <|
  .letPrim (.snd (.var (.there (.there (.there (.there .here)))))) <|
  .letPrim (.add (.var (.there .here)) (.var .here)) <|
  .ret (.var .here)

set_option trace.Complexity.arenaPath true

#count_heartbeats in
theorem complete (hx : x < 2 ^ w) (hy : y < 2 ^ w) (hz : z < 2 ^ w)
    (hm : x * y < 2 ^ w) (ha : x * y + z < 2 ^ w) :
    PathReady p w limit depth (unpack x y z) ⟨Env.empty, h⟩ cursor := by
  arena_path

#count_heartbeats in
theorem withheld (hx : x < 2 ^ w) (hy : y < 2 ^ w) (hz : z < 2 ^ w)
    (hm : x * y < 2 ^ w) (supply : True → x * y + z < 2 ^ w) :
    PathReady p w limit depth (unpack x y z) ⟨Env.empty, h⟩ cursor := by
  arena_path
  trace_state
  all_goals exact supply trivial

#print axioms complete
#print axioms withheld
end RecordReplay
```

## Reproduction

Run in WSL from the Windows library directory, starting with the private
R29 C cache. The second stage replaces that cache in the scratch directory.
Use LF for the Markdown. Both stages use Lean 4.28.0-rc1. The negative
input deliberately ends with an unsolved proof. Inspect its diagnostics.

```bash
set -eu
f=docs/design/ProofWorkflow/R31-blind.md
dst=$HOME/complexity-loop-night/agents/r31-blind
rsync -aR $f $dst/
cd $dst
sed -n '/^```lean$/,/^```$/p' $f | sed '1d;$d' > Record.lean
export LEAN_NUM_THREADS=1
export LEAN_PATH="$(lake env printenv LEAN_PATH)"
flock "$HOME/.complexity-loop-build.lock" bash -c 'time lean -j2 --stdin < Record.lean' > base.log 2>&1 || true
grep -E 'error|Used|axioms|^⊢|^real|warning| binding ' base.log
sed -e '/^theorem complete /,/^  arena_path$/d' -e '/^#count_heartbeats in/d' -e 's/ (supply : True → x \* y + z < 2 \^ w)//' -e '/^  trace_state/,$d' Record.lean > Missing.lean
flock "$HOME/.complexity-loop-build.lock" bash -c 'time lean -j2 --stdin < Missing.lean' > missing.log 2>&1 || grep -E 'error|^⊢|^real' missing.log
set -eu
cd ~/complexity-loop-night/agents/r31-blind
rsync -a "$HOME/complexity-loop-night/driver31a/.lake/" .lake/
export LEAN_NUM_THREADS=1
export LEAN_PATH="$(lake env printenv LEAN_PATH)"
for f in Record Missing; do
  sed 's/arena_path/arena_path +reduceBindings/g' "$f.lean" > "$f-new.lean"
  status=0
  flock "$HOME/.complexity-loop-build.lock" bash -c 'time lean -j2 --stdin' < "$f-new.lean" > "$f-new.log" 2>&1 || status=$?
  echo "$f $status"
  grep -E 'error|Used|axioms|^⊢|^real|warning' "$f-new.log" || true
done
for f in base.log missing.log Record-new.log Missing-new.log; do
  awk '/^Used /{i++} /\[Complexity.arenaPath\]/{split($3,t,"="); split($4,n,"=");ticks[i]+=t[2];ns[i]+=n[2];if ($2=="binding") b[i]++; c[i]++} END{for(j in ticks)print FILENAME,j,c[j],ticks[j],ns[j],b[j]+0}' "$f"
done
```

## Engineering log

Independent AI-authored case, proof and measurements. Planning reference
25/25/20/15/10/5 (heap, evidence reuse, calls, control, bounds, diagnostics).
This assignment isolates lexical access and reuse of arithmetic evidence.
No implementation or other author's probes were consulted.

The first draft of Record used an extra `done` after the positive tactic
and just `exact supply trivial` on the control. It failed on the second
copy of the sum bound (8.217 s, incomplete declaration reported sorryAx).
Removed the redundant done and used all_goals before freezing. No changes
after the successful baseline. The delayed implication is available in
withheld, so Missing removes it altogether as the decisive negative.

| Input | Pass | Raw phase ticks | Phase ns summed | binding events | Result |
| --- | --- | ---: | ---: | ---: | --- |
| complete | C | 2557831 | 374933542 | 0 | closed |
| complete | 31a | 2112031 | 654207870 | 9 | closed |
| withheld | C | 3501606 | 497966662 | 0 | two goals then closed |
| withheld | 31a | 2399550 | 662319140 | 9 | two goals then closed |
| Missing | C | 3470068 | 1074396799 | 0 | rejected |
| Missing | 31a | 2368394 | 513184387 | 9 | rejected |

Raw totals sum the emitted arenaPath ticks per tactic. These describe
instrumented phases only. #count_heartbeats printed 112 and 113 for the
two declarations on each pass. Bash real time inside the lock including
imports and tracing was 2.074 s then 3.438 s for Record (both declarations
together), 4.228 s then 3.920 s for Missing. First replay exited 0 and 1
respectively. Single runs show fewer phase ticks with mixed elapsed results.

Both passes reported exactly [propext, Quot.sound] for each finished
theorem. Both withheld traces and both Missing errors showed exactly
two goals `x * y + z < 2 ^ w`, at the addition and return. Missing failed
with unsolved goals, without an exception. No private adapter or explicit
environment rewrites were needed on either pass. The author still supplies
operand, product and sum bounds and writes typed projections. PathReady
checks successful paths only. This establishes no termination or cost
theorem. A future study could test sharing the same residual bound between
a producer and return while preserving rejection when it is unavailable.

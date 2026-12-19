# R29 independent control · 2026-12-20

## Freeze before first trial

Use the cached public path tactic with the manual's successful-read
callback. A dispatch either returns the first word or overwrites it with
a seed and reads positions 1 through n, stopping at the first small word
or returning the last. The long arm has n distinct reads after a real
store. No fixed length or success is assumed. Compare unknown dispatch
(U1, U3), a known short dispatch (K3), and a missing initial read bound
(M1). Expect readiness in U/K and refusal in M. The M identity supplies
no readiness, and the probe clears its premise. Keep complete proofs.

Run each module three times in order U1, M1, U3, K3, stopping repeats
for a timeout or check error. Use the shared lock, one thread in the
environment, direct Lean -j2 with olean output and a 50 s limit per run.
Time inside the lock including imports and output. Report raw IO heartbeat
deltas around tactic evaluation only and open goal counts before done.
Use the same generator and options for replay. No extra tactics after
measurement. Only a separately identified profiling run may enable traces.

```python
from pathlib import Path

header = """import Complexity.Language.Syntax
import Complexity.Computability.Ram.Compiler.Language.Arena.PathTactic

set_option maxHeartbeats 4000000
open Complexity.Language Ram.LanguageCompiler

elab "measure_path" : tactic => do
  let start ← IO.getNumHeartbeats
  Lean.Elab.Tactic.evalTactic (← `(tactic| arena_path))
  let stop ← IO.getNumHeartbeats
  let goals ← Lean.Elab.Tactic.getGoals
  IO.println s!"raw={stop - start} leaves={goals.length}"

source_program Dispatch where
  def pick (q : Buffer Nat) (g : Nat) (seed : Nat) : Nat := do
    if g == 0 then
      let first ← q.get 0
      return first
    else
      q.set 0 seed
"""
for case in ("U1", "M1", "U3", "K3"):
    n = int(case[1])
    src = header
    pad = "      "
    for i in range(1, n + 1):
        src += f"{pad}let v{i} ← q.get {i}\n"
        if i < n:
            src += f"{pad}if v{i} < seed then\n{pad}  return v{i}\n{pad}else\n"
            pad += "  "
    src += f"{pad}return v{n}\n"
    src += """
theorem dispatchReady {q : Buffer .nat} {h : Heap} {w cap d c g seed : Nat}
    (width : 4 ≤ w) (len : q.length < 2 ^ w)
    (guardFits : g < 2 ^ w) (seedFits : seed < 2 ^ w)
"""
    if case == "K3":
        src += "    (short : g = 0)\n"
    if case != "M1":
        src += "    (initial : ∀ {i x : Nat}, h.read q i = .ok x → x < 2 ^ w)\n"
    goal = "PathReady Dispatch.program w cap d Dispatch.pickBody ⟨Dispatch.pick_args q g seed, h⟩ c"
    if case == "M1":
        src += f"""    : let P := {goal}
      P → P := by
  dsimp only
  intro cert
  fail_if_success (clear cert; measure_path; done)
  exact cert
"""
    else:
        src += f"""    : {goal} := by
  measure_path
  done
"""
    src += "#print axioms dispatchReady\n"
    Path("Control" + case + ".lean").write_text(src)
```

## Cached baseline

The WSL scratch used the pre-instrumentation PathTactic olean and the
pinned Lake environment. Each measurement ran in a fresh process under
an exclusive flock on the shared lock file. Wall seconds are monotonic
elapsed time for the timeout-wrapped Lean command. This includes source
generation by the Lean frontend, elaboration, kernel checking and file
output together. Python generation and lock contention are excluded.
Raw heartbeats count allocations during tactic evaluation, including
dispatch through the wrapper. They do not isolate kernel time.

| Case | Wall seconds in order | Median s | Raw counts in order | Open goals per run |
| --- | --- | ---: | --- | ---: |
| U1 | 6.961, 5.863, 8.317 | 6.961 | 2926604, 2926561, 2926576 | 0 |
| M1 | 3.983, 3.702, 3.985 | 3.983 | 5396325, 5396289, 5396369 | 4 |
| U3 | 5.229, 4.467, 4.173 | 4.467 | 8420897, 8420897, 8420897 | 0 |
| K3 | 4.118, 4.592, 4.287 | 4.287 | 7694611, 7694611, 7694611 | 0 |

All twelve module checks exited successfully. M1 consistently left four
goals inside the rejection check. Its final theorem is only the identity.
The counts are residual goals, potentially repeated, with no inference
about the number of distinct missing facts. Lean reported propext and
Quot.sound in all four declarations and Classical.choice also in U1/U3.
Lint reported unused width and redundant done on positives, and unused
premises in the identity. All frozen inputs stayed unchanged.

Authors supplied length, scalar bounds and one initial read callback.
The positive proofs needed no individual index facts, branch splits,
write equations, post-store callbacks or private semantic adapter.
K3 also supplied the guard equality. The wrapper only measures the
public tactic. Readiness remains conditional on success and gives no
execution existence, result specification or cost guarantee.

Median raw counts grew about 2.88× from U1 to U3 as both reads and
branches increased. K3 retained about 91% of U3's count despite a known
short path. Whole-module times vary enough that U1 took longest by
median despite its lowest count. No speed claim follows. Next compare
U3/K3 at branch selection and read evidence boundaries to see which
work persists, and separate M1's failed search from leaf production.

## Phase two · driver29a

Regenerated in a temporary directory and byte-compared all four sources
before syncing the cache in the private scratch with
`rsync -a "$HOME/complexity-loop-night/driver29a/.lake/" .lake/`.
Repeat the frozen protocol above first unchanged, then on separate
Control…Trace.lean copies inserting only
`set_option trace.Complexity.arenaPath true in` immediately before
`theorem dispatchReady`. No library or frozen source edits.

| Case | Median module seconds off / on | Median wrapper raw off / on | Events on | Final leaves off / on |
| --- | ---: | ---: | ---: | ---: |
| U1 | 3.304 / 3.570 | 2930817 / 3105866 | 43 | 0 / 0 |
| M1 | 3.540 / 3.830 | 5406334 / 5773559 | 75 | 4 / 4 |
| U3 | 4.399 / 4.002 | 8440007 / 9037045 | 99 | 0 / 0 |
| K3 | 4.080 / 5.930 | 7690910 / 8177160 | 96 | 0 / 0 |

All 24 checks exited zero with no timeouts. Off emitted no events.
For each traced label, cells give **events / events with goals > 0 /
median inclusive raw ticks**. Sum ticks by label within each run before
taking medians. Counts and per-label goal sequences agreed across three
runs. A dash means no events. Omit `Ram.LanguageCompiler.PathReady.`
after `apply.` for readability. Ticks are raw IO.getNumHeartbeats
increments. Inclusive scopes can overlap. Open subgoals after a rule
can represent progress, so only the final leaves record unresolved work.

| Phase | U1 | M1 | U3 | K3 |
| --- | ---: | ---: | ---: | ---: |
| apply.And.intro | 2/2/1517 | 2/2/1514 | 4/4/3139 | 4/4/3134 |
| apply.ite | 1/1/3665 | 1/1/3680 | 3/3/11218 | 3/3/11219 |
| apply.letPrim | 1/1/3568 | 1/1/3539 | 3/3/10808 | 3/3/10697 |
| apply.read | 2/2/7705 | 2/2/7669 | 4/4/15579 | 4/4/15584 |
| apply.ret | 2/2/5894 | 2/2/5935 | 4/4/11860 | 4/4/11854 |
| apply.seq_write | 1/1/4643 | 1/1/4643 | 1/1/4648 | 1/1/4666 |
| arithmetic | 1/1/47751 | 6/6/219177 | 3/3/168348 | 3/0/201701 |
| assumption | 9/2/320355 | 11/7/473809 | 17/6/1300056 | 17/6/1318183 |
| boolean | 2/2/36159 | 7/7/215946 | 6/6/108567 | 6/6/108641 |
| dispatch | 7/7/929 | 7/7/927 | 15/15/1180 | 15/15/1181 |
| elementary | 3/1/80183 | 8/6/285580 | 9/3/287013 | 9/3/293136 |
| history | 1/0/233163 | 6/6/686732 | 3/0/918355 | - |
| normalize | 2/2/781097 | 7/7/2272007 | 6/6/2121672 | 6/6/2122456 |
| observations | 2/2/5678 | 2/2/5002 | 4/4/10084 | 4/4/10119 |
| premise | 5/5/1541753 | 5/5/1541334 | 11/11/4000113 | 11/11/4000361 |
| split | 2/2/9359 | 7/7/22091 | 6/6/28123 | 6/6/28133 |

M1 retained all four expected leaves. All six history attempts there
left goals. U3 and K3 each emitted 15 dispatch and four read-rule
events. K3 had no history events and closed all three arithmetic goals.
Premise and normalization totals barely changed between U3 and K3.
Inspect those two scopes before attributing the cost to branch selection.

## Revisions B and C · single trials

In the private scratch, run `rsync -a "$HOME/complexity-loop-night/driver29b/.lake/" .lake/`
then replay phase two once per mode. After B finishes, repeat with
`driver29c` for U3 and M1 only, in that order. Rechecked frozen bytes
and theorem-local trace copies before each sync. Same lock, options,
timeout and timing boundaries. No interventions, retries or timeouts.
All 12 processes exited zero.

| Revision and case | Module seconds off / on | Wrapper raw off / on | Events on | Leaves off / on |
| --- | ---: | ---: | ---: | ---: |
| B U1 | 4.235 / 3.402 | 1508624 / 1649154 | 44 | 0 / 0 |
| B M1 | 4.920 / 4.307 | 2693379 / 2992504 | 76 | 4 / 4 |
| B U3 | 3.457 / 3.942 | 4445961 / 4939902 | 100 | 0 / 0 |
| B K3 | 4.333 / 3.855 | 3697603 / 4080765 | 97 | 0 / 0 |
| C U3 | 4.757 / 5.389 | 4445841 / 4939771 | 100 | 0 / 0 |
| C M1 | 4.692 / 4.333 | 2693288 / 2992423 | 76 | 4 / 4 |

Traced events / events with open goals / inclusive raw tick sum,
using phase two labels. Each untraced run emitted zero events.

| Phase | B U1 | B M1 | B U3 | B K3 | C U3 | C M1 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| apply.And.intro | 2/2/1496 | 2/2/1512 | 4/4/3028 | 4/4/3040 | 4/4/3028 | 2/2/1512 |
| apply.ite | 1/1/3652 | 1/1/3643 | 3/3/11089 | 3/3/11044 | 3/3/11089 | 1/1/3643 |
| apply.letPrim | 1/1/3583 | 1/1/3554 | 3/3/10797 | 3/3/10764 | 3/3/10797 | 1/1/3554 |
| apply.read | 2/2/7584 | 2/2/7583 | 4/4/15139 | 4/4/15100 | 4/4/15139 | 2/2/7583 |
| apply.ret | 2/2/5901 | 2/2/5943 | 4/4/11669 | 4/4/11581 | 4/4/11669 | 2/2/5943 |
| apply.seq_write | 1/1/4551 | 1/1/4657 | 1/1/4570 | 1/1/4563 | 1/1/4570 | 1/1/4657 |
| arithmetic | 1/1/47850 | 6/6/219125 | 3/3/168403 | 3/0/201785 | 3/3/168403 | 6/6/219125 |
| assumption | 9/2/301053 | 11/7/463084 | 17/6/1233946 | 17/6/1252376 | 17/6/1233946 | 11/7/463084 |
| boolean | 2/2/36312 | 7/7/215987 | 6/6/104098 | 6/6/104183 | 6/6/104098 | 7/7/215987 |
| dispatch | 7/7/904 | 7/7/912 | 15/15/1155 | 15/15/1156 | 15/15/1155 | 7/7/912 |
| elementary | 3/1/80174 | 8/6/281329 | 9/3/267700 | 9/3/274165 | 9/3/267700 | 8/6/281329 |
| history | 1/0/233283 | 6/6/686799 | 3/0/918868 | - | 3/0/918857 | 6/6/686799 |
| normalize | 2/2/48030 | 7/7/210605 | 6/6/311723 | 6/6/312274 | 6/6/311700 | 7/7/210582 |
| observations | 2/2/5661 | 2/2/5005 | 4/4/10072 | 4/4/10120 | 4/4/10072 | 2/2/5005 |
| premise | 5/5/370119 | 5/5/370296 | 11/11/1336885 | 11/11/1337657 | 11/11/1336885 | 5/5/370296 |
| prepare | 1/1/468357 | 1/1/468201 | 1/1/468249 | 1/1/468488 | 1/1/468249 | 1/1/468206 |
| split | 2/2/9365 | 7/7/21402 | 6/6/27507 | 6/6/27535 | 6/6/27507 | 7/7/21402 |

B added one prepare event per pass. U3 normalization fell from
2121672 ticks (A median) to 311723, with 468249 for preparation.
Excluding prepare, B matched A's first traced label and goal-count
sequence in each case. C matched B including prepare. Traced axiom
reports agreed. Without the initial read bound M1 still left four
goals and all six history attempts left work. U3 still used the
entry bounds and callback without manual splits or store transport.
Neither case measures maximum traversal depth.

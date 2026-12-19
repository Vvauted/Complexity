# R29 independent holdout · 2026-12-20

## Registration before first run

Follow a link twice in one natural-word buffer. Let x = a[i] and
y = a[x]. When y < x, shorten the link by storing y at i and return
x - y. Otherwise return x. The two indices may coincide. No write
precedes either load. Use the typed statement interface to avoid frontend
costs. The independent scalar control computes an unsigned difference
in either order after a comparison.

Require PathReady at arbitrary width, limit, depth and cursor, conditional
on successful execution. Check view length, both loaded words, comparison,
store index and payload, subtraction operands and both returns. The author
supplies length and initial payload bounds. Successful reads supply index
safety. Remove only the payload bound in the negative run. A successful
source load need not fit a machine word. For example at width 2 the
contents [1, 4] at i = 0 allow both reads and the second load overflows.
Count a timeout or unrelated error as inconclusive.

Freeze three independent modules. Concatenate the common block with each
successive block separately, in order Control, Chase, Missing. No retries
with altered proofs, options or tactics. Use the original cache first and
the supplied overlay second. Run without path tracing. Record elapsed
Lean time outside lock acquisition and raw heartbeats around arena_path,
including failures when available. The wrapper rethrows exceptions.
The 25/25/20/15/10/5 priorities remain a planning reference. This holdout
isolates diagnostics and reuse of safety evidence.

```lean
import Complexity.Computability.Ram.Compiler.Language.Arena.PathTactic

open Complexity.Language Ram.LanguageCompiler
open Lean Elab Tactic in
elab "measure_path" : tactic => do
  let stx ← `(tactic| arena_path)
  let start ← IO.getNumHeartbeats
  try
    evalTactic stx
  finally
    let stop ← IO.getNumHeartbeats
    let goals ← getUnsolvedGoals
    IO.println s!"ticks={stop - start} open={goals.length}"

set_option maxHeartbeats 2000000
variable (p : Complexity.Language.Program []) (w limit depth cursor : Nat)
    (h : Heap)
```

```lean
def distance : Complexity.Language.Stmt [] [.nat, .nat] .nat :=
  .letPrim (.lt (.var .here) (.var (.there .here))) <|
    .ite (.var .here)
      (.letPrim (.sub (.var (.there (.there .here))) (.var (.there .here)))
        (.ret (.var .here)))
      (.letPrim (.sub (.var (.there .here)) (.var (.there (.there .here))))
        (.ret (.var .here)))

theorem distanceReady (a b : Nat) (ha : a < 2 ^ w) (hb : b < 2 ^ w) :
    PathReady p w limit depth distance
      ⟨Env.cons a (Env.cons b Env.empty), h⟩ cursor := by
  unfold distance
  measure_path

#print axioms distanceReady
```

```lean
def shorten : Complexity.Language.Stmt [] [.buffer .nat, .nat] .nat :=
  .read (.var .here) (.var (.there .here)) <|
    .read (.var (.there .here)) (.var .here) <|
      .letPrim (.lt (.var .here) (.var (.there .here))) <|
        .ite (.var .here)
          (.seq (.write (.var (.there (.there (.there .here))))
            (.var (.there (.there (.there (.there .here))))) (.var (.there .here)))
            (.letPrim (.sub (.var (.there (.there .here))) (.var (.there .here)))
              (.ret (.var .here))))
          (.ret (.var (.there (.there .here))))

theorem shortenReady (a : Buffer .nat) (i : Nat) (len : a.length < 2 ^ w)
    (values : ∀ j (v : Nat), h.read a j = .ok v → v < 2 ^ w) :
    PathReady p w limit depth shorten
      ⟨Env.cons a (Env.cons i Env.empty), h⟩ cursor := by
  unfold shorten
  measure_path

#print axioms shortenReady
```

```lean
def shorten : Complexity.Language.Stmt [] [.buffer .nat, .nat] .nat :=
  .read (.var .here) (.var (.there .here)) <|
    .read (.var (.there .here)) (.var .here) <|
      .letPrim (.lt (.var .here) (.var (.there .here))) <|
        .ite (.var .here)
          (.seq (.write (.var (.there (.there (.there .here))))
            (.var (.there (.there (.there (.there .here))))) (.var (.there .here)))
            (.letPrim (.sub (.var (.there (.there .here))) (.var (.there .here)))
              (.ret (.var .here))))
          (.ret (.var (.there (.there .here))))

theorem shortenReady (a : Buffer .nat) (i : Nat) (len : a.length < 2 ^ w) :
    PathReady p w limit depth shorten
      ⟨Env.cons a (Env.cons i Env.empty), h⟩ cursor := by
  unfold shorten
  measure_path
```

## Measurement protocol

In the designated WSL scratch, with f pointing to this file, generate once.

```sh
sed -n -e 31,47p -e 51,65p "$f" > Control.lean
sed -n -e 31,47p -e 69,87p "$f" > Chase.lean
sed -n -e 31,47p -e 91,106p "$f" > Missing.lean
export LEAN_NUM_THREADS=1 LEAN_PATH="$(lake env printenv LEAN_PATH)"
mkdir -p .lake/build/lib/lean
for m in Control Chase Missing; do
  flock -n -E 75 "$HOME/.complexity-loop-build.lock" /usr/bin/time -f %e \
    timeout 60s lean -j2 -o .lake/build/lib/lean/$m.olean $m.lean
done
```

Retry only unstarted jobs (lock status 75). After repeated contention
asynchronous batches used `-w 55` in place of `-n` for
lock acquisition outside the timer. Between passes run
`rsync -a "$HOME/complexity-loop-night/driver29c/.lake/" .lake/`
and refresh the environment. The clock includes imports, checking,
diagnostics and output. Ticks exclude the preliminary unfold and final
declaration checking. An exception can restore the initial goal so the
open count alone does not identify a failing leaf.

## Results

| Cache | Module | Raw ticks | Seconds | Open goals | Lean exit |
| --- | --- | ---: | ---: | ---: | ---: |
| Original | Control | 3,367,121 | 3.33 | 0 | 0 |
| Original | Chase | 4,042,478 | 2.29 | 0 | 0 |
| Original | Missing | 6,757,689 | 4.91 | 3 | 1 |
| driver29c | Control | 1,813,727 | 6.44 | 0 | 0 |
| driver29c | Chase | 2,316,790 | 6.49 | 0 | 0 |
| driver29c | Missing | 3,428,759 | 6.41 | 3 | 1 |

Both caches printed the same dependencies for the two checked proofs.

```text
'distanceReady' depends on axioms: [propext, Quot.sound]
'shortenReady' depends on axioms: [propext, Quot.sound]
```

Raw tactic ticks fell by 46.1% for Control and 42.7% for Chase.
Both versions discharged exactly the same positive statements with
zero author interventions after registration.

In both runs Missing left word bounds for the first load, the second load and the
second value at the comparison. Both index inequalities were visible
by the second load. The first value is eventually bounded by the next
successful read and the length hypothesis, but that evidence is not
present at the earlier obligation. The second value has no such guarantee.

The scalar control uses fewer ticks but takes longer end to end. One
sample per module under shared load cannot establish latency or isolate
the contribution of search, normalization or kernel checking.

This tests the public tactic on typed statements. Authors still encode
the locals and supply the initial bounds. No private lemma or manual
path split was used. The conditional certificate can feed
`PathReady.at_exec` given an actual successful execution. It supplies
neither source totality nor a result, frame or price theorem. A useful
next measurement would separate repeated failed safety checks from
distinct missing premises across unrelated structures.

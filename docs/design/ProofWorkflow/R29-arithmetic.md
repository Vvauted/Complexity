# R29 arithmetic · independent phase one

## Freeze before measurement

The arithmetic author owns only this log and private scratch. R29 emphasizes
diagnostics within the usual 25/25/20/15/10/5 planning split. Test a deep
dependent scalar chain at the typed source statement interface. No generated
frontend or machine adapter. The first result is a nonlinear product. Each
round adds x, doubles the running value and adds y. After n rounds the value
is 2^n xy + (2^n - 1)(2x + y). Nonnegative terms make that envelope cover
all intermediate results. Keep both operands, the constant and product in
range independently. At w = 3, x = y = 2 these four bounds hold but the
first double is 12. Dropping room must therefore leave a safety gap.
The return uses the newest local. There are 1 + 3n primitives and no heap
accesses. No execution existence, price or termination claim is made.

The following Python 3 generator fixes all Lean text and proof attempts.
S checks just the source, P attempts complete readiness, N exposes the
unprotected goals directly, G requires rejection and then the full proof.
An error in N alone does not certify rejection for the intended reason.
Use default Lean options, no tracing, three fresh runs each for S and P
where feasible and one each for N and G. Stop repeating a timeout.
Use elapsed wall time inside the lock (including imports and olean output,
excluding lock wait), 50 seconds per process. Preserve raw scratch output.
Command heartbeat counts, where supported, are not kernel-only measurements.

```python
from pathlib import Path
header = """import Complexity.Computability.Ram.Compiler.Language.Arena.PathTactic

open Complexity.Language Ram.LanguageCompiler

variable {signatures : List Signature} {program : Program signatures}
  {w limit depth cursor x y : Nat} {h : Heap}

#count_heartbeats in
def cascade (x y : Nat) : Stmt signatures [] .nat :=
"""
for n in (1, 3, 7, 15):
    ops = [".mul (.nat x) (.nat y)"] + [
        ".add (.var .here) (.nat x)",
        ".mul (.var .here) (.nat 2)",
        ".add (.var .here) (.nat y)"] * n
    source = header + "".join("  .letPrim (" + op + ") (\n" for op in ops)
    source += "  .ret (.var .here)" + ")" * len(ops) + "\n"
    for mode in "SPNG":
        code = source
        if mode != "S":
            code += """
#count_heartbeats in
theorem cascadeReady
    (hx : x < 2 ^ w) (hy : y < 2 ^ w) (two : 2 < 2 ^ w)
    (prod : x * y < 2 ^ w)
"""
            if mode != "N":
                code += f"    (room : {2**n} * (x * y) + {2**n-1} * (2 * x + y) < 2 ^ w)\n"
            code += """    : PathReady program w limit depth (cascade x y) ⟨Env.empty, h⟩ cursor := by
  unfold cascade
"""
            if mode == "G":
                code += "  fail_if_success (clear room; arena_path; done)\n"
            code += "  arena_path\n  done\n"
        Path(f"Arith{mode}{n}.lean").write_text(code)
```

```bash
export LEAN_NUM_THREADS=1 LEAN_PATH="$(lake env printenv LEAN_PATH)"
mkdir -p .lake/build/lib/lean
for n in 1 3 7 15; do
  for mode in S P N G; do
    m=Arith$mode$n
    for i in 1 2 3; do
      status=0
      flock "$HOME/.complexity-loop-build.lock" /usr/bin/time -f %e -o "$m.$i.time" timeout -k 1s 50s lean -j2 -o ".lake/build/lib/lean/$m.olean" "$m.lean" >"$m.$i.log" 2>&1 || status=$?
      echo "$m $i $status $(tail -1 "$m.$i.time")"
      grep -E "heartbeats|error:" "$m.$i.log" | head -5
      if [[ $status -ge 124 || $mode == N || $mode == G ]]; then break; fi
    done
  done
done
```

## Frozen uninstrumented results

Times in seconds. S and P show three samples with median in bold.
N and G are single runs. HB is the S command reading.

| Ops | HB | S | P | N seconds / goals (distinct) | G seconds |
|---:|---:|---|---|---|---|
|4|41|**3.63**, 4.44, 2.01|2.92, 2.56, **2.62**|3.21 / 6 (3)|5.04|
|10|79|1.65, 2.35, **1.68**|3.77, **3.79**, 4.10|3.34 / 18 (9)|3.94|
|22|153|1.47, 3.35, **1.56**|6.49, 5.58, **5.74**|4.04 / 42 (21)|12.31|
|46|302|1.61, **1.62**, 2.12|**17.86**, 16.40, 18.99 failed|9.14 / error|10.65 failed|

All S passed. Through 22 operations P and G closed without residuals.
N left two occurrences per distinct result bound, starting with
`x * y + x < 2 ^ w` at the producer and next operand. At 46 all theorem
modes hit nested simp errors, with maximum recursion depth in P.
G failed inside the guard. No safety conclusion there. No wall timeout.
The theorem command readings were flat (P/G 156, N 98), even on errors.
Use these only as reported by Lean. Module timing varies even for S.

## Phase two protocol

In the same private scratch after recording the baseline, run once per
theorem module in each mode. Leave original files intact. The trace copy
adds a scoped option immediately before the theorem command.

```bash
rsync -a "$HOME/complexity-loop-night/driver29a/.lake/" .lake/.
export LEAN_NUM_THREADS=1 LEAN_PATH="$(lake env printenv LEAN_PATH)"
for n in 1 3 7 15; do
  for mode in P N G; do
    m=Arith$mode$n
    sed '9,$ { /^#count_heartbeats in/i set_option trace.Complexity.arenaPath true in
    }' "$m.lean" > "Trace$m.lean"
    for prefix in "" Trace; do
      a=$prefix$m
      status=0
      flock "$HOME/.complexity-loop-build.lock" /usr/bin/time -f %e -o "$a.b.time" timeout -k 1s 50s lean -j2 -o ".lake/build/lib/lean/$a.olean" "$a.lean" >"$a.b.log" 2>&1 || status=$?
      echo "$a $status $(tail -1 "$a.b.time")"
    done
  done
done
```

## A · paired measurements

Throughout, run suffix is n. Outcome applies to both runs. Numbers are
residual goal counts, depth denotes a recursion limit. For each emitted
`[Complexity.arenaPath]` line group by label within that module, sum
`ticks=` and count lines. Cells give inclusive raw IO.getNumHeartbeats
increments / events, with a third count for elementary and arithmetic
events reporting `goals=0`. These units differ from Lean option units.
A dash means no observed event. The two apply labels use their final name.
G aggregates both attempts where emitted. Failed runs show partial events.
No inference about kernel replay, exhaustive coverage or exclusive costs.

|Run|Off/on s|Outcome|dispatch|letPrim|ret|assumption|boolean|normalize|split|elementary|arithmetic|history|
|---|---|---|---|---|---|---|---|---|---|---|---|---|
|P1|2.61/2.63|pass|471/5|13865/4|2906/1|526967/5|166688/5|2046445/5|47409/5|589672/13/7|1140174/6/6|–|
|N1|2.02/2.58|6|471/5|13895/4|2916/1|228304/5|165495/5|2045099/5|47354/5|390213/13/7|158834/6/0|3816/6|
|G1|2.91/4.52|pass|710/10|27802/8|5810/2|755472/10|332126/10|4090711/10|94774/10|980287/26/14|1299530/12/6|3816/6|
|P3|4.05/5.94|pass|633/11|35813/10|3006/1|749394/11|255636/11|5207787/11|115043/11|1688074/31/13|4464147/18/18|–|
|N3|3.53/3.89|18|633/11|35958/10|3006/1|433571/11|252347/11|5203464/11|114970/11|1138888/31/13|501902/18/0|10056/18|
|G3|5.19/5.83|pass|1034/22|71707/20|6031/2|1182907/22|508033/22|10408873/22|230047/22|2827556/62/26|4965754/36/18|10056/18|
|P7|8.06/10.45|pass|957/23|83538/22|3214/1|1196305/23|433881/23|14775221/23|252133/23|3926880/67/25|15239522/42/42|–|
|N7|4.95/4.55|42|957/23|83843/22|3243/1|845510/23|426857/23|14762138/23|251947/23|2666427/67/25|1288245/42/0|22538/42|
|G7|9.32/12.55|pass|1682/46|167310/44|6450/2|2041854/46|860735/46|29535094/46|504099/46|6595046/134/50|16526958/84/42|22538/42|
|P15|15.01/22.61|depth|1421/42|176561/42|–|1559791/42|622237/42|41802718/42|470606/41|7493784/123/44|45182893/79/79|–|
|N15|13.30/12.01|depth|1421/42|177068/42|–|1443054/42|607965/42|41748091/42|470077/41|5105358/123/44|2788882/79/0|41845/79|
|G15|15.09/10.63|depth|1421/42|177100/42|–|1442908/42|608062/42|41738790/42|469943/41|5108687/123/44|2789166/79/0|41845/79|

P7 arithmetic and normalization are comparable. P15 ends with a normalize
event on the 42nd letPrim before any return event. Even the last successful
arithmetic leaf there does not establish the whole theorem.

## B · prepared rules

For B then C, sync in scratch with
`rsync -a "$HOME/complexity-loop-night/driver29b/.lake/" .lake/`
(replace 29b with 29c for C). Repeat the inner prefix loop above over
the table rows in order with m = Arith followed by the run name. Use
.revB. and .revC. in place of .b. for timing and log suffixes only.
Reuse the same source and trace copies.

|Run|Off/on s|Outcome|prepare|dispatch|letPrim|ret|assumption|boolean|normalize|split|elementary|arithmetic|history|
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
|P1|3.16/2.40|pass|520581/1|457/5|13895/4|2885/1|527050/5|166627/5|439946/5|47116/5|589571/13/7|1140441/6/6|–|
|N1|2.11/2.41|6|519895/1|457/5|13879/4|2918/1|228379/5|165468/5|438334/5|47083/5|390115/13/7|158833/6/0|3816/6|
|P7|6.51/6.79|pass|520352/1|943/23|83498/22|3224/1|1196248/23|434047/23|8257465/23|249365/23|3926276/67/25|15241264/42/42|–|
|P15|14.89/19.11|depth|520479/1|1407/42|176423/42|–|1560009/42|622090/42|26707286/42|465424/41|7492331/123/44|45183713/79/79|–|
|N15|6.91/7.38|depth|519950/1|1407/42|177097/42|–|1442957/42|608051/42|26644163/42|464841/41|5103734/123/44|2789091/79/0|41841/79|

P7 preparation plus normalization uses 8,777,817 raw ticks versus
14,775,221 normalization ticks in A. Arithmetic still closes 42 leaves.
N1 retains six obligations. P15 again stops during the 42nd binding.
No inference of stable wall speedup from single paired trials.

## C · iterative worklist

|Run|Off/on s|Outcome|prepare|dispatch|letPrim|ret|assumption|boolean|normalize|split|elementary|arithmetic|history|
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
|P15|36.37/37.44|depth|520474/1|1407/42|176423/42|–|1560009/42|622090/42|26707263/42|465424/41|7492331/123/44|45183713/79/79|–|
|G15|18.74/14.84|depth|520330/1|1407/42|177185/42|–|1442947/42|608057/42|26631746/42|464768/41|5107157/123/44|2789263/79/0|41841/79|
|P7|9.88/9.14|pass|520357/1|943/23|83498/22|3224/1|1196248/23|434047/23|8257442/23|249365/23|3926276/67/25|15241264/42/42|–|

P7 retains one return and all 42 arithmetic closures. P15 and G15
both report nested simp recursion depth errors. G15 fails inside the
guard, with zero of 79 arithmetic events closing and 79 history events.
P15 closes 79 but also has only 41 split events for 42 bindings and no
return event, as in B. The last visible label alone cannot identify the
recursive operation responsible. No wall timeouts or proof interventions.

The public `PathReady` proof uses one unfold and `arena_path` with no
private bridge. The author still supplies the operand, literal, product
and overall range bounds. A useful independent comparison would hold
operation count fixed and vary dependency depth to separate statement
count from expression growth. No library or client changes.

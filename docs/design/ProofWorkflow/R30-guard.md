# R30 guard · continuation evidence

## Before trial · 2026-12-20 07:10 +08

Reference split 25/25/20/15/10/5. This boundary check focuses on reuse,
calls and documentation. The coordinator owns the driver. This file and
the standalone CallObservations guide belong to the boundary check.

Freeze an independent source caller reading index zero through a helper,
then using the returned index to call the same helper on another buffer.
No separation premise is needed for two reads. Require successful reads
of i and x respectively, both descriptor lengths and both values in range,
and 1 ≤ available. Keep arbitrary heaps, widths, cursors, limits and
available depths. Both calls use depth zero inside, unchanged cursor,
readCodeSize + 4 per body, +2 initialization inside each callCost, then
a four-step caller return. Check this same expression in both versions.

1. Explicit conjunction gives index and heap equality. Use them before the
   second invocation. A missing second read or index range must stay open.
2. Hide the first result behind an abstract relation with a supplied
   elimination rule and guard heap equality by a proposition. Require
   evidence for both. Until then neither a word bound nor a read at entry
   licenses substituting the heap or guessing the index.
3. Check the depth residual independently of observations and reject an
   omitted initialization charge. Exercise an ordinary goal outside the
   continuation interface after driver freeze. Keep the successful proofs
   beside the guards. These are checks of proof behavior, not lower bounds.

Use only the existing measured rules first. Compare author introductions,
projections, rewrites and adapters on the same statements after freeze.
Check one direct Lean process in the assigned locked WSL scratch.

## Baseline · 2026-12-20

The sandbox denied WSL launch. The scoped elevated invocation worked.
The first Lean run rejected grouped source parameters at line 29
(`unexpected identifier; expected ':'`). Spelling out both Buffer Nat
annotations fixed parsing. Operations, assumptions and prices stayed frozen.
Both whole proofs checked before adding the depth and charge guards.
The final direct `lean -j2` run in r30-guard under the shared lock exited
0 in about 8 s including launch and synchronization. No aggregate build.

Each caller manually introduces four binders twice, splits one conjunction
and substitutes the first result and heap. Only the guarded caller applies
an elimination rule for P and proves G to use heap preservation. The second
return needs just its width. Shared leaf work consists of one general
fetch totality proof, its direct conjunction specialization and one measured
read proof. There is no private continuation adapter. The Unit function
delays an existing depth fact solely to exhibit the residual.

Seven local failure checks cover changing one initialization charge,
missing depth, missing second read, missing both copies of index range,
missing abstract elimination, direct heap equality and missing guard.
They check specific proof attempts with positive controls, not logical
independence. The guarded contract is deliberately weaker than the actual
read. Both heaps are related by evidence before the next call. This
does not exercise writes, allocation, fixed imports or a RAM launch.

After freeze, compare the same proofs and charges, including rejection on
an unrelated goal and retention of evidence at the intermediate call.
The baseline uses only `arena_invoke` and `arena_return_step`.

## Frozen replay · driver30a

Synced the supplied .lake cache into r30-guard. The unchanged baseline
passed there (about 8 s). Named the two examples as private theorems for
the audit. Source declarations, leaf proofs, hypotheses, cursor, depth and
`charge + (charge + 4)` remained identical. The first Resume replay passed
(about 18 s including lock and launch). No phase-two proof failure or
adjustment. All seven guards remain. An eighth rejects `arena_resume` on
the actual depth inequality before closing it with supplied evidence.

| Manual continuation work per caller | Before | Direct | Guarded |
| --- | ---: | ---: | ---: |
| Binder introductions | 8 | 0 | 0 |
| Explicit conjunction splits | 1 | 0 | 1 |
| Result and heap substitutions | 2 | 0 | 2 |
| Explicit final return steps | 1 | 0 | 0 |

Each proof uses one named and one unnamed resume. Four names remain in
the first command. The direct proof uses the surviving range for i.
The guarded proof keeps its original split for names, applies identify
and supplies allow. Neither caller gains a private adapter. Input reads,
word ranges, depth and the measured helper are still supplied.

A locked scratch copy of the full guide with `#print axioms` for direct
and guarded passed in about 6 s. Both reported only propext,
Classical.choice and Quot.sound. Timings include synchronization and
are diagnostic only. A useful next check is a write followed by a read
justified by a partial frame at a distinct intermediate heap.

## Separate replay · driver30b

Synced driver30b/.lake into the same private scratch and replayed the
exact A guide under the same shared lock. First direct module check
exited 0. Both second invocations compose at the effect reached by the
first resume, without any conversion of the continuation. The only
`change` commands are the original deliberately failing price check and
the display of the depth residual. All eight checks and both original
`charge + (charge + 4)` goals passed. This client already passed on A,
so it shows no further step reduction or evidence about other effects.

Count each tactic command, including nested positive proof steps, counting
each negative probe once and excluding terms inside invocations.
Both callers use five commands for traversal (one initial return step,
two invokes and two resumes). Direct totals 19 with five probes, five
commands to delay, expose, discharge and restore depth, and four to
state and prove the two input controls. Guarded totals 15 with three
probes, one split, two local equations and their two proofs, and two
substitutions. Its inline postcondition witness and the three shared
leaf proofs are unchanged. No adapter or source edit.

The separate B scratch audit exited 0 (about 28 s with lock and launch).
`#print axioms` for both private theorems again listed only propext,
Classical.choice and Quot.sound.

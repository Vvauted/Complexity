# R38 documentation client

## Freeze before the driver

Write a nonrecursive decimal encoder with two named calls. For n < 10
return n + 48. Otherwise call tensCode n and unitsCode n in order and
return high * 256 + low. The tens helper uses n / 10 + 48 for n < 100
and (n / 10) % 10 + 48 otherwise. The units helper uses n + 48 for
n < 10 and n % 10 + 48 otherwise. Use the ordinary compiled program
and any heap. No extra assumptions about the intermediate result or heap.

* tensCode under n < 100 has work 21 and internal depth 0.
* unitsCode under 10 ≤ n has work 20 and internal depth 0.
* The caller assumes n < 100. Split on n < 10. Core work is 15 for
  one digit and 4 + (callCost tensCode 21 + (callCost unitsCode 20 + 12)) + 2
  for two. Add 2 for the outer function. Internal depth is 0 or 1.

Compare the old structural cost and depth passes with pairing the
already checked leaf contracts. Check a depth proof on the wrong input
domain for the same leaf, an absent depth proof, zero depth on the
two-call path, and one missing work unit. Keep all proof obligations and
price expressions fixed. A refused structural comparison does not prove
that a smaller semantic bound is impossible. No width or totality claim.

## Previous public API

The exact attempts and diagnostics are saved as matching .lean and .out
files under ~/complexity-loop-night/agents/r32-guard/R38Guide. No other
client informed this choice.

* Attempt01 at 19:0 reported “elaboration function for
  `Complexity.Language.Syntax.sourceProgram` has not been implemented”.
  `Syntax.Core` needed the public `Complexity.Language.Syntax` import.
  Subsequent missing names and environment errors cascaded from that.
* Attempt02 at 62:2 could not apply the depth maximum to a fixed zero
  for unitsCode. Providing the false test as `Nat.not_lt.mpr large`
  selected the correct arm. Early simp in pack left the structural
  passes with raw execution goals at 75:2, 79:14, 87:2 and 91:14.
  Use the existing statement mono rules before the structural steps.
  The tens cost pass already closed its goal, so remove an unused omega.
* Attempt03 left only the core price comparisons at 76:2 and 79:2.
  Unfold primCodeSize for the short arm and use Nat.add_assoc to place
  the false jump charge on the long arm.
* Baseline passed with no diagnostics before syncing driver38a. Its
  byte-compared copy is read-only. The independent proofs in the guide
  use ram_source_cost_intro and ram_source_depth_intro, statement mono,
  branch-specific structural steps and one all_goals omega per long arm.
  This preserves the branch-dependent capacity and the same exact budget.
  A uniform maximum would lose the single-digit depth zero claim.

## Frozen driver38a

Replaced only the proof API import and appended the paired proofs.
PairedFirst was the first actual replay. Keep the two original caller
proofs as the checked comparison.

* At 112:4 the short-arm simp left
  `4 + (4 + (2 * fieldCount signatures[packId].result + 2) + 3) ≤ 15`.
  At 115:6 the offered `small : n < 100` met `10 ≤ n`. At 117:4 the
  long-arm comparison left
  `4 + (4 + (2 * fieldCount signatures[packId].result + 4)) ≤ 14`.
  The explicit fieldCount simp argument was unused. Definitional
  reduction via Nat.le_refl closes both, with the frozen prices.
* ControlsFirst solved the first inequality by omega. At 117:6 the next
  goal was again `10 ≤ n`, so changing the premise order alone failed.
  The long-arm control with both facts already supplied was at the
  price and depth comparisons at 147:4 and 148:4. The two extra premise
  bullets caused those mismatches and 149:2 had no remaining goals.
* Give the paired caller `have large : 10 ≤ n := Nat.le_of_not_gt digit`
  before the step. Together with small it serves both traversals.
  ControlsSecond passed. The missing-depth invocation failed immediately,
  leaving its fallback tactics unreachable (warning 143:74). Removing
  the fallback and writing the refusal checks as complete terms gave
  Final with no diagnostics.

## Comparison

Count nonblank declaration lines without comments. Include each named
binding of an existing pair. Common code includes the program, twoDigits
and four leaf proofs (ten tactic lines). No precondition adapter or new
price function is required. No intrinsic reduction of elaboration effort
was measured.

| Caller work | Separate proofs | Paired proof |
| --- | ---: | ---: |
| Proof body lines excluding leaf packaging | 16 | 12 |
| Caller header lines | 6 | 4 |
| Extra named leaf packages, declarations / lines | 0 / 0 | 2 / 6 |
| Total including headers and packages | 22 | 22 |
| Explicit argument introductions and case splits (each) | 2 | 1 |
| Structural step commands | 4 | 2 |
| Internal structural traversals over both arms | 4 | 4 |
| Final price and depth comparisons | 4 | 4 |

The old long arms each use one all_goals omega. The paired script states
one lower bound and uses two extra reflexivity steps. Sharing the
case split did not make this complete example shorter after counting
both named packages. Those constructors may be reused by other callers.
The author still supplies the branch partition, leaf domains, arithmetic
and both resource schedules. No induction or read transport occurs here.

## Refusals and verification

checkDomain proves an alternative units depth on n < 10 and checks
rejection with the original units work on 10 ≤ n. A different slot and
absent depth also fail. The matched constructor succeeds. checkLimits
uses the two-digit arm only. Submitting unitsCost without its depth
fails where unitsPair succeeds. The actual inferred comparisons reduce
to the full two-call expression and 1 ≤ 1. The proof checks the negations
of the comparisons against one less core unit and depth zero, then
supplies the full bounds. The same outer +2 is present in both cases.
These are separate controls, with no extra restrictions on packPair.

Used the pinned LEAN_PATH, LEAN_NUM_THREADS=1 and direct lean -j2 under
~/.complexity-loop-second.lock for each run. In R38Guide/Audit.lean
the two original caller statements typechecked directly with packPair.cost
and packPair.depth. Separate #print axioms checks on the four leaf proofs,
two old callers, three paired proofs, two controls and two projections
reported only propext, Quot.sound and, except on the two leaf depth
proofs, Classical.choice. No Lake build. Codex authored this client.

Next investigate why the same scalar inequality remains twice after
sequential calls. Distinct intermediate heaps and local contexts still
matter for state-sensitive hypotheses. Also check whether simplifying
the result type index can restore the old one-step price comparisons.

## A diagnostic on the long arm

In a separate scratch copy of PairedFirst.lean, insert the following
immediately after `ram_source_bounds_step using [tensPair, unitsPair]`.
There is no `have large`. Keep the original failing closing commands and
all earlier artifacts. The inspection reads the goals without solving them.

```lean
    trace_state
    run_tac
      let goals ← Lean.Elab.Tactic.getGoals
      Lean.logInfo m!"long arm goals = {goals.length}"
      if let g₁ :: g₂ :: _ := goals then
        let a ← g₁.getDecl
        let b ← g₂.getDecl
        let xs := a.lctx.getFVarIds
        let ys := b.lctx.getFVarIds
        let t ← Lean.instantiateMVars a.type
        let u ← Lean.instantiateMVars b.type
        Lean.logInfo m!"same targets = {t == u}, same local IDs = {xs == ys}"
        for x in xs, y in ys do
          let p := a.lctx.get! x
          let q := b.lctx.get! y
          let s ← Lean.instantiateMVars p.type
          let r ← Lean.instantiateMVars q.type
          Lean.logInfo m!"{p.userName} / {q.userName}, same ID = {x == y}, same type = {s == r}"
```

Ran R38Guide/LongArm.lean once on driver38a under the second lock with
lean -j2. The separate LongArm.out retains the complete trace and the
expected original errors. The inspection itself succeeded. The four
open goals were the cost precondition, depth precondition, work comparison
(neg.budget) and depth comparison (neg.capacity), in that order.

```text
long arm goals = 4
same targets = true, same local IDs = false

case neg.h.cost.body.body.body.hpre
n : ℕ
heap : Heap
small : n < 100
digit : ¬n < 10
value✝ : Value Ty.nat
heap✝ : Heap
⊢ 10 ≤ n

case neg.h.depth.body.body.body.hpre
n : ℕ
heap : Heap
small : n < 100
digit : ¬n < 10
value✝ : Value Ty.nat
heap✝ : Heap
⊢ 10 ≤ n
```

Yes, the two mathematical leaves ask for exactly the same fact here.
After instantiating metavariables, Lean expression equality returned
true for the two targets and for every corresponding local type. The
internal packPair declaration and the visible n, heap, small and digit
have identical free-variable IDs across the goals. Only the first call's
return value and intermediate heap have fresh IDs in each traversal.
The pretty printer renders both pairs as value✝ and heap✝. Neither
occurs in the target or in the two caller hypotheses. Thus the common
branch context suffices for this particular proof. This gives no
equality between the two fresh heaps or between the two return values.

## Revision B

After the A checks, synced only driver38b's .lake in the same private
scratch. Compared the Windows guide to R38Guide/Final.lean byte for byte.
Rechecked Final first without changes, then the unmodified A diagnostic
LongArm and the independent Audit. The B outputs are separate files under
R38Guide/B. Each direct lean -j2 run held the second lock separately.

Final passed on the first run including all refusal checks. Audit passed
with the two original projection types and the same 13 axiom reports.
LongArm retained its intentionally stale closing commands. The trace now
has three goals. The second goal is the work comparison, so the old
pairwise ID diagnostic now compares a precondition with a budget.

```text
long arm goals = 3
case neg.h.cost.body.body.body.hpre
n : ℕ
heap : Heap
small : n < 100
digit : ¬n < 10
value✝ : Value Ty.nat
heap✝ : Heap
⊢ 10 ≤ n
case neg.budget
case neg.capacity
```

LongArm still failed on the original short-arm price at 112:4 and wrong
small proof at 133:6. At 134:6 the old omega now encountered the price
goal. The former work simp ran on depth and the last bullet had no goals
at 136:4. The following separate checks start from the passing A audit
and preserve the program, both domains, prices, projections and controls.

```python
from pathlib import Path

root = Path("R38Guide")
audit = (root / "Audit.lean").read_text()
old = """  · have large : 10 ≤ n := Nat.le_of_not_gt digit
    ram_source_bounds_step using [tensPair, unitsPair]
"""
assert audit.count(old) == 1
once = """  · ram_source_bounds_step using [tensPair, unitsPair]
    · exact Nat.le_of_not_gt digit
"""
delay = """  · have later : Unit → n < 100 := fun _ => small
    clear small
    ram_source_bounds_step using [tensPair, unitsPair]
    trace_state
    · guard_target = n < 100
      fail_if_success (clear later; omega)
      exact later ()
    · guard_target = 10 ≤ n
      fail_if_success (clear digit; omega)
      exact Nat.le_of_not_gt digit
"""
for name, arm in [("Once", once), ("Delay", delay)]:
    dst = root / "B" / (name + ".lean")
    text = audit.replace(old, arm)
    if not dst.exists():
        dst.write_text(text)
    assert dst.read_text() == text
```

Both Once and Delay passed on their first runs. A single
`exact Nat.le_of_not_gt digit` closes the shared leaf in Once. No private
adapter, new assumption, new bound or compiler change was needed.

| Long arm after the paired step | Mathematical goals | Work and depth comparisons | Total |
| --- | ---: | ---: | ---: |
| A without large | 2 | 2 | 4 |
| B without large | 1 | 2 | 3 |
| A or B with large | 0 | 2 | 2 |
| B with small delayed, no large | 2 | 2 | 4 |

Delay kept the first call's `n < 100` goal in the caller's context.
The second call's `10 ≤ n` goal retained the additional result and
intermediate heap. Clearing the respective witness made omega fail in
each branch. The two goals differ in both target and context. This
control does not isolate a difference of binder types alone. The
original wrong-domain, wrong-slot, absent-depth, zero-depth and
insufficient-work controls also passed. The independent B audit and
both scratch variants showed only the same standard axioms as A.

The unchanged A script already projects the lower bound once. Moving that
one line after the step leaves the caller at 12 body lines, 22 declaration
lines with both packages, one split and four comparisons overall. There
are still two structural traversals per arm. Kept the public guide
unchanged. The measured benefit is one fewer obligation when the author
has not already supplied the lower bound.

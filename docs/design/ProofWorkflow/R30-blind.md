# R30 independent transfer check

## Freeze before baseline

Use the allocation and read rules from the ReturnCall manual with a new
three-call caller. The first peek binds an unused scalar. Its heap equation
must support the second peek at the actual allocated heap. Only the second
result feeds addition. Expect depth one, one retained cell, one fresh call
(body 38 plus initialization), two peek calls (each readCodeSize + 4 plus
initialization), then increment and scalar return. Check equal inferred
prices and identical quantified inputs. Reject stale heap reuse, recovery
of a cleared read and an increment without its range premise.

The reviewer owns this replay only. The reference split is 25/25/20/15/10/5
for heap, reuse, calls, control flow, bounds and diagnostics. This check
focuses on the first three because one discarded value still has an effect
contract and a charge.

## Baseline

```lean
import Complexity.Computability.Ram.Compiler.Language.Arena.Measured.Allocation
import Complexity.Computability.Ram.Compiler.Language.Arena.Measured.ReturnStep
import Complexity.Language.Syntax

namespace Blind
open Complexity.Language Ram.LanguageCompiler

source_program Probe where
  def fresh (x : Nat) : Buffer Nat := do
    let xs ← Buffer.alloc 1 x
    return xs

  def peek (xs : Buffer Nat) : Nat := do
    let x ← xs.get 0
    return x

  def twice (x : Nat) : Nat := do
    let xs ← fresh x
    let _ignored ← peek xs
    let y ← peek xs
    return y + 1

theorem freshTotal : FunctionTotal Probe.program Probe.freshId (fun _ _ => True)
    (fun args _ xs finish => finish.read xs 0 = .ok args.head) := by
  ram_source_total_intro (x)
  intro h _
  refine (TotalWP.alloc_iff _ _ _).mpr ?_
  exact (TotalWP.ret_iff _).mpr (h.read_alloc (τ := .nat) x Nat.zero_lt_one)

theorem peekTotal (x : Nat) : FunctionTotal Probe.program Probe.peekId
    (fun args h => h.read args.head 0 = .ok x)
    (fun _ h y finish => y = x ∧ finish = h) := by
  ram_source_total_intro (xs)
  intro h loaded
  refine TotalWP.read loaded ?_
  exact (TotalWP.ret_iff _).mpr ⟨rfl, rfl⟩

variable {w limit c x : Nat} {h : Heap} {xs : Buffer .nat}

theorem freshRun (positive : 0 < w) (small : x < 2 ^ w) (room : c + 1 ≤ limit) :
    ArenaReturns Probe.program w limit 0 Probe.freshBody ⟨Probe.fresh_args x, h⟩
      c (c + 1) (14 * 1 + 18 + 6) := by
  refine ArenaMeasured.alloc small room ?_
  exact ArenaMeasured.ret (Nat.one_lt_two_pow positive.ne') ⟨_, rfl, rfl, le_rfl⟩

theorem peekRun (loaded : h.read xs 0 = .ok x)
    (fits : xs.length < 2 ^ w) (small : x < 2 ^ w) :
    ArenaReturns Probe.program w limit 0 Probe.peekBody ⟨Probe.peek_args xs, h⟩
      c c (readCodeSize + 4) := by
  refine ArenaMeasured.read loaded fits (Nat.two_pow_pos w) small ?_
  exact ArenaMeasured.ret small ⟨_, rfl, rfl, le_rfl⟩

def price : { b : Nat // ∀ {w limit c x : Nat} {h : Heap},
    0 < w → x < 2 ^ w → x + 1 < 2 ^ w → c + 1 ≤ limit →
    ArenaReturns Probe.program w limit 1 Probe.twiceBody
      ⟨Probe.twice_args x, h⟩ c (c + 1) b } :=
  ⟨_, by
    intro w limit c x h positive small safe room
    arena_return_step
    arena_invoke using (freshRun positive small room), freshTotal
    intro buf mid loaded fits
    arena_return_step
    fail_if_success have stale : mid = h := by rfl
    fail_if_success have stale : h.read buf 0 = .ok x := by assumption
    fail_if_success have missing : mid.read buf 0 = .ok x := by clear loaded; assumption
    arena_invoke using (peekRun loaded (by assumption) small), (peekTotal x)
    intro ignored afterFirst firstPost firstFits
    obtain ⟨_, same⟩ := firstPost
    subst afterFirst
    arena_return_step
    arena_invoke using (peekRun loaded (by assumption) small), (peekTotal x)
    fail_if_success solve | clear safe; intro y last post yr; obtain ⟨eq, _⟩ := post; subst y; arena_return_step
    intro y last post yr
    obtain ⟨eq, _⟩ := post; subst y
    arena_return_step⟩

#eval price.val
#print axioms freshTotal
#print axioms peekTotal
#print axioms price
theorem changed (h : Heap) (x : Nat) : (h.alloc (τ := .nat) 1 x).2 ≠ h := by
  intro eq
  have bad := congrArg (fun k : Heap => k.objects.size) eq
  simp only [Heap.alloc_size] at bad
  omega

theorem charge : price.val = 252 := by rfl
#print axioms changed
#print axioms charge
end Blind
```

## Replay protocol fixed before object sync

The initial baseline passed in 59.536 s including lock wait and printed 252.
Added the independent heap inequality and literal price checks after that
measurement. Run the complete block first. Then sync the supplied objects
and apply only these edits to the same block (original line numbers).

* Insert `import Complexity.Computability.Ram.Compiler.Language.Arena.Measured.Resume` first.
* Replace lines 61–62 with `arena_resume as buf mid loaded fits`.
* Replace lines 67–70 with `arena_resume`.
* Replace line 72 with `fail_if_success solve | clear safe; arena_resume`.
* Replace lines 73–75 with `arena_resume⟩`.

Keep tactic indentation at four spaces. The final angle closes the subtype.

## Results

In the private WSL cache, extract the fenced block as Base.lean. Use the
pinned lake environment for LEAN_PATH, LEAN_NUM_THREADS=1, and a single
shared-lock `lean -j2 -o .lake/build/lib/lean/Base.olean Base.lean`.
After the baseline, sync driver30a's .lake/ into the private .lake/ and
repeat with Replay in place of Base using the edits above. No library
source edits or new adapters. Both complete checks exited 0 on first
attempt (107.156 s and 13.660 s including lock wait, unsuitable for a
speed comparison). Both printed 252 and accepted `charge` by reflexivity.
This is a body bound, excluding the outer launch. The two internal reads
remain charged even though only one scalar is consumed.

Both runs reported propext and Quot.sound for peekTotal and changed.
freshTotal, price and charge also used Classical.choice. All four
negative checks passed. Definitional equality could not identify mid
with h. Assumption could neither move the read back to h nor recover
it after clearing loaded. The final step could not close without safe.
These are tactic checks. Independently, changed proves the actual
allocator grows the object table, ruling out heap equality for every h.

Counting only the three positive continuations, nine lines (ten tactics)
became three lines (three tactics). Explicit introductions went from
three groups of four to zero, with four names still supplied via as.
Two conjunction eliminations, two substitutions and three explicit
return steps disappeared. The first substitution transported the read
through the ignored call. The second exposed x for increment safety.
The initial return step and three explicit invocations remain. Authors
still select both totality and measurement proofs, supply the read and
word evidence, capacity and depth, and state the cursor change.

This covers an unused bound result in a call chain, not the standalone
sequence rule. It does not exercise partial frames or publish an outer
RAM launch. Next check whether a single point observation can survive
an intervening write via a proved frame when no whole-heap equation
is available, with an overlapping write as the negative case.

## B replay after A

In the same private scratch, run
`rsync -a "$HOME/complexity-loop-night/driver30b/.lake/" .lake/`
and repeat the locked Replay.lean command above. The original A file
was reused verbatim. B exited 0 on the first run (49.630 s including
lock wait). Both direct transitions composed, fresh to peek and peek
to peek. The first resume names the new buffer, heap, read and range.
Pass loaded to peekRun and discharge the range by assumption. After
the ignored peek, plain resume lets the identical invocation reuse
loaded. No change conversions or extra adapters were needed on either
version. B saves no further steps on this caller.

The caller retains eight positive top-level tactics (one input intro,
one arena_return_step, three arena_invoke and three arena_resume),
plus two nested by-assumption proofs. The two totality proofs retain
four steps each and the two measured leaves two each. Separately,
all four fail_if_success checks passed, changed retained its four
steps, and charge proved the printed 252 by rfl. Depth one, cursor
growth by one and all inputs were unchanged.

B's `#print axioms` reported propext and Quot.sound for peekTotal
and changed, with Classical.choice additionally for freshTotal,
price and charge. This result covers these direct calls only.

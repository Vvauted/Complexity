# R33 independent transfer review

## Design before checking

Test a burst accumulator. A deposit registers a positive batch, a flush
consumes all pending work and reports its size. Try two slots of different
arities and result types. Charge deposits for later linear work and keep
unspent credit at the endpoint. Check a separate two-call cut for exact
accesses. Only the review owns this client. The three public modules are frozen.

The reference allocation is 25% heap and frames, 25% evidence reuse,
20% contracts, 15% control flow, 10% bounds and 5% diagnostics.
This check concentrates on reuse, contracts and physical space because
the transfer question concerns preloaded calls.

## Client

```lean
import Complexity.Computability.Ram.Compiler.Language.Arena.Series.Amortized
import Complexity.Computability.Ram.Compiler.Language.Arena.Series.Space

open Ram Ram.LanguageCompiler Complexity.Language
namespace BurstReview

inductive Op where
  | deposit (k : Nat)
  | flush

open Op

def update (n : Nat) : Op → Nat
  | deposit k => n + k
  | flush => 0

def ok (capacity n : Nat) : Op → Prop
  | deposit k => 0 < k ∧ n + k ≤ capacity
  | flush => 0 < n

def bill (base rate : Nat) (_ : Nat) : Op → Nat
  | deposit k => base + rate * k
  | flush => base

def sigs : List Signature := [⟨[.nat, .nat], .bool⟩, ⟨[.nat], .nat⟩]
variable (p : Complexity.Language.Program sigs)

def slot : Op → Fin sigs.length
  | deposit _ => ⟨0, by decide⟩
  | flush => ⟨1, by decide⟩

def plan : ArenaSeries p Nat Op where
  slot := slot
  args n r := match r with
    | deposit k => .cons n (.cons k .empty)
    | flush => .cons n .empty
  expected n r := match r with
    | deposit _ => true
    | flush => n
  next := update

variable {w limit capacity base rate cap : Nat}
  {rep : Nat → Session.State w limit → Prop}

theorem batch
    (put : ∀ n k s, rep n s → 0 < k → n + k ≤ capacity →
      ∃ c : (plan p).Call n (deposit k) s, rep (n + k) c.next ∧
        c.outcome.result.steps ≤ base ∧ c.depth + 1 ≤ cap)
    (drain : ∀ n s, rep n s → 0 < n →
      ∃ c : (plan p).Call n flush s, rep 0 c.next ∧
        c.outcome.result.steps ≤ base + rate * n ∧ c.depth + 1 ≤ cap)
    {m rs start} (initial : rep m start) (legal : (plan p).Legal (ok capacity) m rs) :
    ∃ endState steps words frames,
      (plan p).Run m start rs endState steps words frames ∧
      (plan p).Eval m start.heap rs endState.heap ∧
      rep ((plan p).finish m rs) endState ∧
      steps + rate * (plan p).finish m rs ≤ rate * m + (plan p).charges (bill base rate) m rs ∧
      frames ≤ cap ∧ words.card ≤ limit + frames * ABI.frameSize (programControl p) := by
  obtain ⟨t, steps, words, frames, run, post, cost, peak⟩ :=
    (plan p).run_amortized (cap := cap) (fun n => rate * n) (bill base rate)
      (by
        intro n r s h a
        cases r with
        | deposit k =>
          obtain ⟨c, next, time, depth⟩ := put n k s h a.1 a.2
          refine ⟨c, next, ?_, depth⟩
          change c.outcome.result.steps + rate * (n + k) ≤ rate * n + (base + rate * k)
          rw [Nat.mul_add]
          omega
        | flush =>
          obtain ⟨c, next, time, depth⟩ := drain n s h a
          refine ⟨c, next, ?_, depth⟩
          change c.outcome.result.steps + rate * 0 ≤ rate * n + base
          simpa [Nat.add_comm] using time) initial legal
  exact ⟨t, steps, words, frames, run, run.source, post, cost, peak, run.heapAccesses_card_le⟩

theorem cut {s : Session.State w limit} {n k : Nat}
    (a : (plan p).Call n (deposit k) s)
    (b : (plan p).Call (n + k) flush a.next) :
    (plan p).Run n s [deposit k, flush] b.next
      (a.outcome.result.steps + b.outcome.result.steps)
      (a.outcome.heapAccesses ∪ b.outcome.heapAccesses)
      (max (a.depth + 1) (b.depth + 1)) := by
  have one : (plan p).Run n s [deposit k] a.next a.outcome.result.steps
      a.outcome.heapAccesses (a.depth + 1) := by
    simpa using ArenaSeries.Run.cons a (.nil _ _)
  have two : (plan p).Run ((plan p).finish n [deposit k]) a.next [flush] b.next
      b.outcome.result.steps b.outcome.heapAccesses (b.depth + 1) := by
    simpa using ArenaSeries.Run.cons b (.nil _ _)
  fail_if_success
    have dropped : (plan p).Run n s [deposit k, flush] b.next
      (a.outcome.result.steps + b.outcome.result.steps)
      b.outcome.heapAccesses (max (a.depth + 1) (b.depth + 1)) := one.append two
  exact one.append two

example {s other : Session.State w limit} {n k : Nat}
    (a : (plan p).Call n (deposit k) s)
    (b : (plan p).Call (n + k) flush other)
    (linked : other = a.next) :
    (plan p).Eval n s.heap [deposit k, flush] b.next.heap := by
  fail_if_success exact (cut p a b).source
  subst other
  exact (cut p a b).source

example : ¬ (plan p).Legal (ok 6) 0 [deposit 4, flush, flush] := by
  simp [ArenaSeries.Legal, plan, ok, update]

theorem valid : (plan p).Legal (ok 6) 0 [deposit 4, flush, deposit 5] := by
  simp [ArenaSeries.Legal, plan, ok, update]

example {s : Session.State w limit} {n k d : Nat}
    (launch : FunctionArenaLaunch p ((plan p).slot (deposit k)) d limit s.placement
      ((plan p).args n (deposit k)) s.heap s.cursor s.entry)
    (out : FunctionArenaExecution p ((plan p).slot (deposit k)) d limit s.placement
      ((plan p).args n (deposit k)) s.heap s.entry)
    (reply : out.value = (plan p).expected n (deposit k)) :
    (plan p).Call n (deposit k) s := by
  fail_if_success exact ⟨d, launch, out, rfl⟩
  fail_if_success exact ⟨d + 1, launch, out, reply⟩
  exact ⟨d, launch, out, reply⟩

theorem residual {steps : Nat}
    (h : steps + rate * (plan p).finish 0 [deposit 4, flush, deposit 5] ≤
      rate * 0 + (plan p).charges (bill base rate) 0 [deposit 4, flush, deposit 5]) :
    steps ≤ 3 * base + 4 * rate := by
  change steps + rate * 5 ≤ rate * 0 + (base + rate * 4 + (base + (base + rate * 5 + 0))) at h
  omega

#print axioms valid
#print axioms residual
#print axioms batch
#print axioms cut
#print axioms ArenaSeries.run_amortized
#print axioms ArenaSeries.Run.source
#print axioms ArenaSeries.Run.append
#print axioms ArenaSeries.Run.heapAccesses_card_le
end BurstReview
```

## Reproduction and failures

From PowerShell in the standalone library root, with the pinned WSL cache.
The first command builds the three modules in order. The second extracts
the single Lean fence into the assigned scratch. Each Lean invocation
takes the same exclusive lock.

```powershell
wsl.exe -e bash -lc 'set -eu; dst="$HOME/complexity-loop-night/agents/r33-blind"; rsync -aR Complexity/Computability/Ram/Compiler/Language/Arena/Series.lean Complexity/Computability/Ram/Compiler/Language/Arena/Series/Amortized.lean Complexity/Computability/Ram/Compiler/Language/Arena/Series/Space.lean "$dst/"; cd "$dst"; export LEAN_NUM_THREADS=1 LEAN_PATH="$(lake env printenv LEAN_PATH)"; mkdir -p .lake/build/lib/lean/Complexity/Computability/Ram/Compiler/Language/Arena/Series; for m in Complexity/Computability/Ram/Compiler/Language/Arena/Series Complexity/Computability/Ram/Compiler/Language/Arena/Series/Amortized Complexity/Computability/Ram/Compiler/Language/Arena/Series/Space; do echo "$m"; flock "$HOME/.complexity-loop-second.lock" lean -j2 -o .lake/build/lib/lean/$m.olean $m.lean; done'
wsl.exe -e bash -lc 'set -eu; dst="$HOME/complexity-loop-night/agents/r33-blind"; rsync -aR docs/design/ProofWorkflow/R33-blind.md "$dst/"; cd "$dst"; export LEAN_NUM_THREADS=1 LEAN_PATH="$(lake env printenv LEAN_PATH)"; sed -n "/^...lean$/,/^\x60\x60\x60$/p" docs/design/ProofWorkflow/R33-blind.md | sed "1d;\$ d" > Blind.lean; flock "$HOME/.complexity-loop-second.lock" lean -j2 Blind.lean'
```

Sandboxed WSL returned access denied. The approved WSL retry initially
descended one directory too far (rsync 23), and an overescaped destination
failed with rsync 11. Starting in the library and using ordinary quotes
worked. An early locked signature probe ran before Amortized was built
and failed on its missing object file. After all three modules exited
successfully, the probe rejected `Env.nil` and `Ty.word`. The client uses
`Env.empty` and `Ty.nat`. The first full client check passed. The final
pass isolates the dropped-union check and adds the residual calculation.

## What transfers

* **Types.** The deposit slot accepts two naturals and returns a Boolean.
  Flush accepts one natural and returns a natural. Both use the same program.
  The schedule supplies the pending count as a preloaded argument.
* **Proof.** Deposits take at most `base` steps and reserve `rate * k`.
  Flushing spends at most `base + rate * n` and clears the pending count.
  These are local contract obligations. The author supplies two cases,
  distributivity and arithmetic. The API handles induction, next memory,
  telescoping, frame maxima, source erasure and distinct-address bounds.
  No private induction or second execution witness is needed.
  At capacity six, depositing four, flushing and depositing five is legal.
  Five units of work remain, so canceling their credit leaves
  `3 * base + 4 * rate` steps at most. A second consecutive flush is illegal.
* **Controls.** The cut needs the predecessor's returned memory even when
  the model matches. Its exact union cannot generally be replaced by the
  last access set. These are elaboration checks, not claims that two sets
  always differ. Reflexivity cannot supply the expected reply for an
  arbitrary outcome. A launch at depth `d` cannot instantiate depth
  `d + 1`. The model legality proofs are independent of executions.
* **Execution boundary.** No concrete program or initial arena was
  constructed. The batch theorem is conditional on a representation,
  initialization and two real call contracts. The author still owes
  source correctness and termination independently of budgets, actual
  effects and alias preservation, width, placement, capacity, depth and
  compiler-derived prices. Erasure observes the supplied run. It does
  not establish independent source totality from scratch. Driver work,
  argument loading and live-space measurement are outside this check.

Final Lean exit was zero. The axiom audit for `valid` and `residual` reported
`propext` and `Quot.sound`. The other six printed declarations also used
`Classical.choice`. No other axioms were reported.

The only explicit singleton bookkeeping was in the separate cut check,
where both calls needed normalization of empty suffixes. A future
`Call` to singleton `Run` rule could remove those two proofs. First try
a concrete heap-backed batch with a disjoint observer and verify that
the representation survives both slots without a private frame adapter.

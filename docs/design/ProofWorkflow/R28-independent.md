# R28 independent relay

Frozen before running either proof. Two observations, an arbitrary Nat edit,
a Boolean mark, a reload and a second Nat edit carrying that reload. Neither
object identity nor cell equality is fixed. The second observation can be
affected twice. No extra validity premises.

Concatenate the following blocks in order 1, 2, 3 for the baseline
(insert 2 before the variable declarations in 1), or 1, 4 for replay.
Append 5 to check rejection.

```lean
import Complexity.Computability.Ram.Compiler.Language.Arena.PathTactic
import Complexity.Language.Heap.Frame
open Complexity.Language

variable {h0 h1 h2 h3 : Heap} {a b p q : Buffer .nat} {flag : Buffer .bool}
  {i j k s t x oldP oldQ y z B : Nat}
  (rp : h0.read p s = .ok oldP) (rq : h0.read q t = .ok oldQ)
  (bp : oldP < B) (bq : oldQ < B)
  (wa : h0.write a i x = .ok h1)
  (wf : h1.write flag j true = .ok h2)
  (ry : h2.read p s = .ok y)
  (wb : h2.write b k y = .ok h3)
  (rz : h3.read q t = .ok z)

include rp rq bp bq wa wf ry wb rz
theorem relay (bx : x < B) : y < B ∧ z < B := by
```

```lean
private theorem carry {h f : Heap} {u v : Buffer .nat} {m n d e L : Nat}
    (r : h.read v n = .ok d) (bd : d < L)
    (w : h.write u m e = .ok f) (be : e < L) :
    ∃ c : Nat, f.read v n = .ok c ∧ c < L := by
  by_cases obj : u.object = v.object
  · by_cases addr : u.offset + m = v.offset + n
    · have safe : v.Valid h ∧ n < v.length := by
        unfold Heap.read at r
        split at r
        · contradiction
        · rename_i vs found
          split at r
          · rename_i ex
            split at r
            · exact ⟨⟨vs, found, ex⟩, by assumption⟩
            · contradiction
          · contradiction
      exact ⟨e, Heap.read_write_alias w safe.1 obj safe.2 addr, be⟩
    · exact ⟨d, (Heap.read_write_of_ne_cell w obj addr).trans r, bd⟩
  · exact ⟨d, (Heap.read_write_of_ne w obj).trans r, bd⟩
```

```lean
  obtain ⟨u, ru, bu⟩ := carry rp bp wa bx
  obtain ⟨v, rv, bv⟩ := carry rq bq wa bx
  rw [Heap.read_write_of_type_ne wf (by decide), ru] at ry
  cases ry
  have rv2 : h2.read q t = .ok v :=
    (Heap.read_write_of_type_ne wf (by decide)).trans rv
  obtain ⟨c, rc, bc⟩ := carry rv2 bv wb bu
  rw [rc] at rz
  cases rz
  exact ⟨bu, bc⟩
#print axioms relay
#print axioms carry
```

```lean
  constructor
  · read_bound
  · read_bound
#print axioms relay
```

```lean
theorem missing : y < B ∧ z < B := by
  constructor
  · read_bound
  · read_bound
```

## Results · 2026-12-20

I used the public Heap API in the pre-cached private WSL directory for
the prior proof. I then synchronized the frozen driver28a .lake/ into
that directory. The shared header and theorem statement stayed identical.
Each module ran separately with the pinned environment, one thread
in the environment and the shared lock.

```sh
export LEAN_NUM_THREADS=1 LEAN_PATH="$(lake env printenv LEAN_PATH)"
mkdir -p .lake/build/lib/lean
flock "$HOME/.complexity-loop-build.lock" lean -j2 -o ".lake/build/lib/lean/$m.olean" "$m.lean"
```

* Prior passed. The private helper takes 20 nonblank lines including
  its signature. Two alias decisions and three read splits recover
  validity and index safety on the hit path. The 10-line theorem body
  uses three helper applications, two type frames over one Boolean
  write, and two value identifications. Counts exclude axiom commands.
* Replay failed on both calls, including the first goal whose incoming
  store value already has a direct bound. The three-line attempt with
  zero helpers closed 0/2 goals. Both errors read
  `read_bound needs a matching successful read, a prior bound and evidence for each intervening store`.
  Lean printed sorryAx during error recovery. There is no accepted
  automated theorem. The second call has no hypothesis from the first
  conjunct and would have to recover the bound for y itself.
* Reject repeated both errors and reported the same two failures in
  missing. Without bx, a single shared Nat cell initially zero with
  B = x = 1 and a separate valid Boolean cell allows y = z = 1.
  This rejection alone cannot establish discrimination.

The author supplies four successful reads, three successful writes,
two initial bounds and one replacement bound. No private adapter was
eliminated in a checked proof. This comparison measures the displayed
manual route, without a minimality claim. It covers local read bounds
only. It makes no claim about arena_path, prices, or termination.
A useful next diagnostic would identify the first unsupported read or
write edge and distinguish it from a missing replacement inequality.
The errors alone do not locate that edge.

As controls after replay, Prior passed again on the frozen cache.
Both times relay and carry reported only propext, Classical.choice
and Quot.sound. Boundary (block 1 through include, then block 5)
failed independently at both read_bound calls with the same message.
Use module names Prior, Replay, Reject and Boundary respectively for m.
The failed blocks document the original attempts. Only Prior is a proof.

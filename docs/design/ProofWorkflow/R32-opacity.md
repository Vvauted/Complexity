# R32 B independent review of observation visibility

Read three cells of a returned view. The caller reads the header, then a guarded
field, then a field behind an abstract predicate, and returns the last word.
Keep the entry heap arbitrary and allow the callee to advance the cursor.

```lean
import Complexity.Computability.Ram.Compiler.Language.Arena.Measured.FramedCall

open Complexity.Language Ram.LanguageCompiler

namespace ThreeFields

abbrev sigs : List Signature := [⟨[], .buffer .nat⟩]
abbrev make : Fin sigs.length := ⟨0, by decide⟩

abbrev packet (P Q : Prop) : Prop := P ∧ Q

theorem consume (prog : Program sigs) (start : Heap)
    (w limit d c n price a b z : Nat)
    (Gate : Prop) (Seal : Prop → Prop)
    (run : ArenaReturns prog w limit d (prog.body make)
      ⟨Env.empty, start⟩ c n price)
    (total : FunctionTotal prog make (fun _ _ => True)
      (fun _ _ buf h => packet (h.read buf 0 = .ok a)
        (packet (Gate → h.read buf 1 = .ok b) (Seal (h.read buf 2 = .ok z)))))
    (ha : a < 2 ^ w) (hb : b < 2 ^ w) (hz : z < 2 ^ w)
    (access : Gate ∧ (∀ P, Seal P → P)) :
    ArenaReturns prog w limit (d + 1)
      (.call make .nil
        (.read (.var .here) (.nat 0)
          (.read (.var (.there .here)) (.nat 1)
            (.read (.var (.there (.there .here))) (.nat 2) (.ret (.var .here))))))
      ⟨Env.empty, start⟩ c n
      (callCost prog make (price + 2) +
        (readCodeSize + (readCodeSize + (readCodeSize + (2 * fieldCount .nat + 2))))) := by
  arena_call using run, total as buf h obs fits
  apply ArenaReturns.read (value := a)
  · assumption
  · exact fits
  · exact ha
  apply ArenaReturns.read (value := b)
  · change h.read buf 1 = .ok b
    suffices guarded : Gate → h.read buf 1 = .ok b from guarded access.1
    clear access
    fail_if_success have leaked : h.read buf 1 = .ok b := by assumption
    fail_if_success have leaked : h.read buf 1 = .ok b := by heap_frame
    assumption
  · exact fits
  · exact hb
  apply ArenaReturns.read (value := z)
  · change h.read buf 2 = .ok z
    suffices sealedRead : Seal (h.read buf 2 = .ok z) from access.2 _ sealedRead
    clear access
    fail_if_success have leaked : h.read buf 2 = .ok z := by assumption
    fail_if_success have leaked : h.read buf 2 = .ok z := by heap_frame
    assumption
  · exact fits
  · exact hz
  exact ArenaReturns.ret hz

#print axioms consume

end ThreeFields
```

## Reproduction and comparison

In a private WSL scratch with the pinned revision B build cache, copy the
fenced Lean block verbatim into `ThreeFields.lean` and run

```bash
export LEAN_NUM_THREADS=1 LEAN_PATH="$(lake env printenv LEAN_PATH)"
mkdir -p .lake/build/lib/lean
flock "$HOME/.complexity-loop-second.lock" lean -j2 \
  -o .lake/build/lib/lean/ThreeFields.olean ThreeFields.lean
```

For the previous workflow replace only the `arena_call` line with

    arena_invoke using run, total
    arena_resume as buf h obs fits
    obtain ⟨header, guardedRead, hiddenRead⟩ := obs

Both complete scripts passed. Both printed
`'ThreeFields.consume' depends on axioms: [propext, Classical.choice, Quot.sound]`.
The first Lean attempt used `abbrev make : Fin sigs.length := 0`.
It failed at `OfNat (Fin sigs.length) 0` before reaching the tactic.
The explicit bounded index fixed the signature projections. A redundant
`all_goals try trivial` after the call did nothing and was removed.

Removing only `obtain` from the previous workflow reproduced a failure at
the first `assumption` in `tail.loaded` (line 33). The context retained the
entire wrapped `obs`. The implication and sealed leaf also failed lookup.
This failed diagnostic run is excluded from the successful axiom checks.

## Evidence and limits

The two nested `packet` applications expose three leaves. Only the header
is an unconditional read. At each later read, `change` checks the precise
equation on the returned heap. The outer proof supplies the missing evidence
through `suffices`. Inside each subproof, `clear access` runs before both
negative checks. Neither assumption lookup nor framing can produce the bare
equation. Lookup still finds the implication and the sealed proposition
respectively. The seal is an arbitrary predicate parameter with an explicit
elimination rule. This checks abstraction without introducing an axiom.

The composed command saves one invocation/resumption step and one explicit
destructuring. No private proof adapter was added. The author still supplies
the measured callee and its independent total contract, all three word bounds,
the gate and the seal rule. The three read rules still need their values and
descriptor bounds. The callee price, initialization, three reads and return
are charged on the same path, with the same final cursor `n` in both proofs.
The theorem is conditional on the callee certificates. It proves a measured
statement bound, without constructing a concrete allocator or a launch.
No disjointness or whole-array preservation is claimed. A useful next check
would place the guarded read inside a branch that establishes its gate,
keeping the opposite path free of that read and its charge.

# R37 independent review

Frozen before replay. Compare the default continuation with local guard
normalization against opt-in guard exposure on an offset window lookup.
Keep the same child, assumptions, branch order and read proofs. Infer the
price in a subtype and check its projection by reduction. The middle cell
requires both comparisons. The expected suffix is 4 + 4 + max
(4 + max (9 + 3) (9 + 2) + 3) (9 + 2) = 27. Check the original
post-call cursor, all three read witnesses and the axiom dependencies.
Use the shortest working default proof before enabling the option.

```lean
import Complexity.Computability.Ram.Compiler.Language.Arena.Measured.FramedCall

open Complexity.Language Ram.LanguageCompiler
namespace Blind37

abbrev sigs : List Signature := [⟨[], .nat⟩]
abbrev child : Fin sigs.length := ⟨0, by decide⟩

def window (lo hi delta : Nat) : Stmt sigs [.buffer .nat] .nat :=
  .call child .nil (
    .letPrim (.add (.var .here) (.nat delta)) (
      .letPrim (.le (.nat lo) (.var .here)) (
        .ite (.var .here)
          (.letPrim (.lt (.var (.there .here)) (.nat hi)) (
            .ite (.var .here)
              (.read (.var (.there (.there (.there (.there .here)))))
                (.var (.there (.there .here))) (.ret (.var .here)))
              (.read (.var (.there (.there (.there (.there .here)))))
                (.nat hi) (.ret (.var .here)))))
          (.read (.var (.there (.there (.there .here))))
            (.nat lo) (.ret (.var .here))))))

def reference (p : Program sigs) (w lim d start next fee : Nat)
  (h : Heap) (b : Buffer .nat) (n lo hi delta : Nat)
  (run : ArenaReturns p w lim d (p.body child) ⟨Env.empty, h⟩ start next fee)
  (total : FunctionTotal p child (fun _ initial => initial = h)
    (fun _ initial v final => v = n ∧ final = initial))
  (order : lo ≤ hi) (top : hi < 2^w) (sum : n + delta < 2^w)
  (width : b.length < 2^w)
  (cells : ∀ i : Nat, lo ≤ i → i ≤ hi →
    ∃ v : Nat, h.read b i = .ok v ∧ v < 2^w) : { price : Nat // ArenaReturns p w lim (d + 1) (window lo hi delta)
    ⟨Env.cons b Env.empty, h⟩ start next price } := by
  apply Subtype.mk
  unfold window
  arena_call using run, total
  · fail_if_success have _lower : lo ≤ n + delta := by assumption
    fail_if_success have _upper : n + delta < hi := by assumption
    rename_i lower upper
    simp at lower upper
    obtain ⟨v, read, ok⟩ := cells (n + delta) lower (Nat.le_of_lt upper)
    exact ArenaReturns.read read width ok (ArenaReturns.ret ok)
  · obtain ⟨v, read, ok⟩ := cells hi order le_rfl
    exact ArenaReturns.read read width ok (ArenaReturns.ret ok)
  · obtain ⟨v, read, ok⟩ := cells lo le_rfl order
    exact ArenaReturns.read read width ok (ArenaReturns.ret ok)

theorem referencePrice (p : Program sigs) (w lim d start next fee : Nat)
  (h : Heap) (b : Buffer .nat) (n lo hi delta : Nat)
  (run : ArenaReturns p w lim d (p.body child) ⟨Env.empty, h⟩ start next fee)
  (total : FunctionTotal p child (fun _ initial => initial = h)
    (fun _ initial v final => v = n ∧ final = initial))
  (order : lo ≤ hi) (top : hi < 2^w) (sum : n + delta < 2^w)
  (width : b.length < 2^w)
  (cells : ∀ i : Nat, lo ≤ i → i ≤ hi →
    ∃ v : Nat, h.read b i = .ok v ∧ v < 2^w) :
    (reference p w lim d start next fee h b n lo hi delta run total order top sum width cells).1 =
      callCost p child (fee + 2) + 27 := by rfl

#print axioms reference
#print axioms referencePrice

def replay (p : Program sigs) (w lim d start next fee : Nat)
  (h : Heap) (b : Buffer .nat) (n lo hi delta : Nat)
  (run : ArenaReturns p w lim d (p.body child) ⟨Env.empty, h⟩ start next fee)
  (total : FunctionTotal p child (fun _ initial => initial = h)
    (fun _ initial v final => v = n ∧ final = initial))
  (order : lo ≤ hi) (top : hi < 2^w) (sum : n + delta < 2^w)
  (width : b.length < 2^w)
  (cells : ∀ i : Nat, lo ≤ i → i ≤ hi →
    ∃ v : Nat, h.read b i = .ok v ∧ v < 2^w) : { price : Nat // ArenaReturns p w lim (d + 1) (window lo hi delta)
    ⟨Env.cons b Env.empty, h⟩ start next price } := by
  apply Subtype.mk
  unfold window
  arena_call +guards using run, total
  · obtain ⟨v, read, ok⟩ := cells (n + delta) (by assumption) (Nat.le_of_lt (by assumption))
    exact ArenaReturns.read read width ok (ArenaReturns.ret ok)
  · obtain ⟨v, read, ok⟩ := cells hi order le_rfl
    exact ArenaReturns.read read width ok (ArenaReturns.ret ok)
  · obtain ⟨v, read, ok⟩ := cells lo le_rfl order
    exact ArenaReturns.read read width ok (ArenaReturns.ret ok)

theorem replayPrice (p : Program sigs) (w lim d start next fee : Nat)
  (h : Heap) (b : Buffer .nat) (n lo hi delta : Nat)
  (run : ArenaReturns p w lim d (p.body child) ⟨Env.empty, h⟩ start next fee)
  (total : FunctionTotal p child (fun _ initial => initial = h)
    (fun _ initial v final => v = n ∧ final = initial))
  (order : lo ≤ hi) (top : hi < 2^w) (sum : n + delta < 2^w)
  (width : b.length < 2^w)
  (cells : ∀ i : Nat, lo ≤ i → i ≤ hi →
    ∃ v : Nat, h.read b i = .ok v ∧ v < 2^w) :
    (replay p w lim d start next fee h b n lo hi delta run total order top sum width cells).1 =
      callCost p child (fee + 2) + 27 := by rfl

#print axioms replay
#print axioms replayPrice

def control (p : Program sigs) (w lim d start next fee : Nat)
  (h : Heap) (b : Buffer .nat) (n lo hi delta : Nat)
  (run : ArenaReturns p w lim d (p.body child) ⟨Env.empty, h⟩ start next fee)
  (total : FunctionTotal p child (fun _ initial => initial = h)
    (fun _ initial v final => v = n ∧ final = initial))
  (order : lo ≤ hi) (top : hi < 2^w) (sum : n + delta < 2^w)
  (width : b.length < 2^w)
  (cells : ∀ i : Nat, lo ≤ i → i ≤ hi →
    ∃ v : Nat, h.read b i = .ok v ∧ v < 2^w) : { price : Nat // ArenaReturns p w lim (d + 1) (window lo hi delta)
    ⟨Env.cons b Env.empty, h⟩ start next price } := by
  apply Subtype.mk
  unfold window
  arena_invoke using run, total
  arena_resume +guards
  · obtain ⟨v, read, ok⟩ := cells (n + delta) (by assumption) (Nat.le_of_lt (by assumption))
    exact ArenaReturns.read read width ok (ArenaReturns.ret ok)
  · have _lower : lo ≤ n + delta := by assumption
    have _stop : ¬ n + delta < hi := by assumption
    fail_if_success have _wrong : n + delta < hi := by assumption
    obtain ⟨v, read, ok⟩ := cells hi order le_rfl
    exact ArenaReturns.read read width ok (ArenaReturns.ret ok)
  · have _stop : ¬ lo ≤ n + delta := by assumption
    fail_if_success have _wrong : lo ≤ n + delta := by assumption
    obtain ⟨v, read, ok⟩ := cells lo le_rfl order
    exact ArenaReturns.read read width ok (ArenaReturns.ret ok)

theorem controlPrice (p : Program sigs) (w lim d start next fee : Nat)
  (h : Heap) (b : Buffer .nat) (n lo hi delta : Nat)
  (run : ArenaReturns p w lim d (p.body child) ⟨Env.empty, h⟩ start next fee)
  (total : FunctionTotal p child (fun _ initial => initial = h)
    (fun _ initial v final => v = n ∧ final = initial))
  (order : lo ≤ hi) (top : hi < 2^w) (sum : n + delta < 2^w)
  (width : b.length < 2^w)
  (cells : ∀ i : Nat, lo ≤ i → i ≤ hi →
    ∃ v : Nat, h.read b i = .ok v ∧ v < 2^w) :
    (control p w lim d start next fee h b n lo hi delta run total order top sum width cells).1 =
      callCost p child (fee + 2) + 27 := by rfl

#print axioms control
#print axioms controlPrice

end Blind37
```

## Replay record

Use only the Lean fence above as Blind37.lean in the assigned scratch.
From Complexity in WSL, with the pinned cache already in place, I used

```bash
set -eu
dst="$HOME/complexity-loop-night/agents/r37-blind"
rsync -aR docs/design/ProofWorkflow/R37-blind.md "$dst/"
cd "$dst"
rsync -a "$HOME/complexity-loop-night/driver37a/.lake/" .lake/
sed -n '/^```lean$/,/^```$/p' docs/design/ProofWorkflow/R37-blind.md | sed '1d;$d' > Blind37.lean
export LEAN_NUM_THREADS=1 LEAN_PATH="$(lake env printenv LEAN_PATH)"
mkdir -p .lake/build/lib/lean
flock "$HOME/.complexity-loop-build.lock" lean -j2 -o .lake/build/lib/lean/Blind37.olean Blind37.lean
```

The cache sync was once before the series. The original runs extracted by
line range while the Lean fence was last. No application or tactic body
was used as a template.

### Default-path development in order

The following are replacement snippets for the reference above. Each
failure was superseded before comparison. No failed declaration is evidence.

1. Initially moved the binders into a section `variable` block and wrote
   `include run total order top sum width cells in` before each declaration.
   `refine ⟨_, ?_⟩` could not synthesize the price. The projection also
   misapplied `fee` where a heap was expected. Restored explicit binders.
2. `refine' ⟨_, ?_⟩` left the Nat goal first, so `unfold window` failed.
   Adding `swap` exposed the statement but `arena_invoke` could not unify
   its charge with the remaining hole. `apply Subtype.mk` worked.
3. The first call script was

```text
  have low := order.trans_lt top
  have shift : delta < 2^w := by omega
  arena_invoke using run, total
  all_goals try rfl
  all_goals try exact fun _ v => nomatch v
  arena_resume
```

   The empty-environment attempt reached a Heap binder and gave missing
   cases. Removing both `all_goals` lines reached the middle read.
4. After `rename_i lower upper` and `simp at lower upper`,
   `cells (n + delta) lower (by omega)` failed to establish the upper
   bound. Direct `Nat.le_of_lt upper` succeeded. The two-step proof passed.
   Removing both auxiliary inequalities and using the combined public
   call rule passed too. This shorter version was frozen before replay.

### Result and audit

The first opt-in attempt is exactly `replay` above. It passed immediately.
A second run added only the two `fail_if_success` checks in `reference`
and the separate `control` and `controlPrice` declarations. It passed too.
The negative checks concern availability via `assumption` at that location.
They do not claim logical independence from the entire context.

| Handwritten proof work | Default | +guards |
| --- | ---: | ---: |
| Nonblank body lines after the subtype declaration, excluding audit checks | 11 | 9 |
| Guard naming and simplification lines | 2 | 0 |
| Explicit uses of comparison evidence for the interior read | 2 | 2 |
| Strict-to-weak conversions | 1 | 1 |
| Interval witness extractions / read and return compositions | 3 / 3 | 3 / 3 |
| Private adapters / supplied caller price annotations | 0 / 0 | 0 / 0 |

The child price `fee` comes from the supplied measured execution.
All three projections reduce to `callCost p child (fee + 2) + 27`.
The larger nested path pays both true jumps. A read costs 5 and the
scalar return costs 4. The projection checks a measured upper bound,
not exact elapsed time for every path. No launch or halt is included.

Direct Lean exited 0. Independent `#print axioms` for `reference`,
`referencePrice`, `replay`, `replayPrice`, `control` and `controlPrice`
each reported exactly `[propext, Classical.choice, Quot.sound]`.
The control uses the split API. It consumes both positive facts on
the interior path, retains the lower comparison when the upper one
fails, and checks the outer negative independently.

The author still supplies measured and total child proofs at the
matching heap, the result and heap relation, endpoint order, word
bounds, and a readable interval with fitting contents. This is a
parametric caller, with an unchanged heap justified by the child's
contract. There is no claim about writes, alias separation, or the
functional value returned by the caller. Both endpoint reads use
ordering alone. Only the interior read needs normalized guards.
The remaining repeated work suggests a read-and-return rule consuming
a bounded interval witness. A useful next check would change the
child heap and require a frame theorem to transfer that witness.

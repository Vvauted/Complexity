# R39 independent study · Unlink the next live node

Frozen before the first path probe. A live chain uses increasing indices with a
self-link as its end marker. Read j = xs[i], then k = xs[j]. When j = k, return
j. Otherwise bypass j by writing xs[i] = k, isolate j by writing xs[j] = j,
and return k. Both writes use the same view. For example the chain 0 → 2 → 3 → 3
at i = 0 becomes 0 → 3 → 3 with 2 → 2. Inactive slots may contain arbitrary
naturals. Closure on successful reads from live nodes, containment of live
indices and nondecreasing links are the author's mathematical invariant.
The last property explains the splice (i = j forces j = k on the same heap)
but is unnecessary for the range proof.

This is a direct typed statement study. All variants prove exactly the same
fixed-cursor implication for every successful execution. They require no
extra word premise for i or for the Boolean comparison. They do require the
view length to fit. There is no claim of totality, reference validity, a
functional postcondition, chain preservation, or a time or space budget.
The second store uses the first store's actual result heap. Neither return
reads that heap, so this does not exercise post-store framing.

```lean
import Complexity.Computability.Ram.Compiler.Language.Arena.PathTactic
import Complexity.Language.Tactic.Observations

open Complexity.Language Ram.LanguageCompiler
namespace R39Independent

def splice : Stmt [] [.buffer .nat, .nat] .nat :=
  .read (.var .here) (.var (.there .here)) <|
  .read (.var (.there .here)) (.var .here) <|
  .letPrim (.eq (.var (.there .here)) (.var .here)) <|
  .ite (.var .here) (.ret (.var (.there (.there .here)))) <|
  .seq (.write (.var (.there (.there (.there .here))))
    (.var (.there (.there (.there (.there .here))))) (.var (.there .here))) <|
  .seq (.write (.var (.there (.there (.there .here))))
    (.var (.there (.there .here))) (.var (.there (.there .here)))) <|
  .ret (.var (.there .here))

structure Chain (h : Heap) (xs : Buffer .nat) (i : Nat) (live : Nat → Prop) : Prop where
  start : live i
  inside : ∀ {a}, live a → a < xs.length
  step : ∀ {a b : Nat}, live a → h.read xs a = .ok b → live b ∧ a ≤ b

variable (p : Program []) (w limit depth cursor : Nat) (h : Heap) (xs : Buffer .nat)
  (i : Nat) (live : Nat → Prop)

def entry : State [.buffer .nat, .nat] :=
  ⟨.cons xs (.cons i .empty), h⟩

theorem late (c : Chain h xs i live) (len : xs.length < 2 ^ w) :
    PathReady p w limit depth splice (entry h xs i) cursor := by
  unfold entry
  arena_path
  all_goals
    obtain ⟨start, inside, step⟩ := c
    grind

theorem early (c : Chain h xs i live) (len : xs.length < 2 ^ w) :
    PathReady p w limit depth splice (entry h xs i) cursor := by
  unfold entry
  apply PathReady.read
  · exact len
  intro j hj
  have lj := (c.step c.start hj).1
  have firstFits := lt_trans (c.inside lj) len
  refine ⟨firstFits, ?_⟩
  apply PathReady.read
  · exact len
  intro k hk
  have lk := (c.step lj hk).1
  have small := lt_trans (c.inside lk) len
  refine ⟨small, ?_⟩
  arena_path

theorem exposed (c : Chain h xs i live) (len : xs.length < 2 ^ w) :
    PathReady p w limit depth splice (entry h xs i) cursor := by
  unfold entry
  fail_if_success
    clear len
    with_observations [c] =>
      arena_path
      all_goals grind
  fail_if_success
    obtain ⟨start, inside, step⟩ := c
    clear inside
    arena_path
    all_goals grind
  with_observations [c] =>
    arena_path
    all_goals grind

theorem projected (c : Chain h xs i live) (len : xs.length < 2 ^ w) :
    PathReady p w limit depth splice (entry h xs i) cursor := by
  unfold entry
  have start := c.start
  have inside := @c.inside
  have step := @c.step
  arena_path
  all_goals grind

end R39Independent
```

## What the author pays for

Each proof unfolds only `entry` once. The checker dispatches on `splice`
without a supplied unfolding. No coordinate simplifier, private range lemma,
custom tactic or per-case contract is needed. To reproduce the counts, insert
`run_tac Lean.logInfo m!"residuals: {(← Lean.Elab.Tactic.getGoals).length}"`
immediately after the final `arena_path` in late, projected and exposed
at the same indentation. This diagnostic alone triggers an unused-tactic
warning. Use `all_goals trace_state` there to inspect local contexts. Counts exclude the negative controls.

| Proof | Explicit work beyond the shared setup | Residuals | Final solver applications |
| --- | --- | ---: | ---: |
| late | One destructuring pattern applied separately at each leaf | 5 | 5 |
| projected | Three local projections once before traversal | 5 | 5 |
| exposed | One record selection before traversal | 5 | 5 |
| early | Two manual reads and two named range proofs, then automatic suffix | 0 | 0 |

The late baseline is a single `all_goals` block. Supplying the three projection
declarations to `grind [Chain.start, Chain.step, Chain.inside]` instead of
destructuring the record left all five goals open in the initial probe.
Local projection and `with_observations` both make ordinary `grind` sufficient.
The latter exposes the record and its immediate fields. None is a universal
strict payload bound recognized by `ReadFacts.deriveAll`. For example, an
unreachable slot may contain 2^w. Demanding a uniform read contract would
exclude that input.

* At the first successful read, closure from `start` gives live j and hence
  j < xs.length < 2^w. Its one residual cannot use a future load. The second
  successful read independently gives j < xs.length in the automatic walk.
* At the second read, closure from live j gives live k. The four checks of
  k < 2^w are at load, equality operand, bypass payload and final return.
  The first two have the same relevant premises. The store adds j ≠ k and
  the return adds both heap transitions. These are the same k, with no
  reload. The sentinel return and isolation payload use j.
* Early discharge uses `start` once, `step` and its first projection twice,
  `inside` and transitivity twice, and `len` twice more for the two buffer
  checks. Each named fit is supplied to a conjunction and remains available.
  Inlining the first fit at the conjunction left two j checks in the suffix
  (comparison and isolation store). Manual `PathReady.read` bypasses the
  checker's automatic index observation. Keeping live j also avoids
  deriving it again for k.

The two `fail_if_success` controls run the complete automatic route after
removing the length premise or the live-index bound, retaining closure in
the latter. These are tactic rejections. For intuition, width 2 and a
four-cell view with a self-link at 0 violate the descriptor range. At width
2 with two cells [1, 4], i = 0 and all naturals live, both reads and writes
can succeed while k overflows. Neither example requires disjoint views.

**Recommendation.** Use selected observations and a final solver here.
Early sharing saves repeated proof search but the manual script is longer.
The counts measure obligations, with no elapsed-time or RAM speedup claim.
If other structures warrant a hook, try it after each actual load before
descending, retaining only closed evidence in that continuation. A fit for
j alone does not carry live j into the derivation for k. Compare a checked
membership consequence against a fit-only hook before extending the API.

## Reproduction

From the standalone library in WSL with the released scratch and pinned
project setup, extract the single Lean block and check it directly.

```sh
set -eu
dst="$HOME/complexity-loop-night/agents/r35-admit"
f=docs/design/ProofWorkflow/R39-independent.md
rsync -a "$HOME/complexity-loop-night/driver36a/.lake/" "$dst/.lake/"
rsync -aR "$f" "$dst/"
cd "$dst"
export LEAN_NUM_THREADS=1 LEAN_PATH="$(lake env printenv LEAN_PATH)"
mkdir -p .lake/build/lib/lean
sed -n '/^```lean$/,/^```$/p' "$f" | tail -n +2 | head -n -1 > R39Independent.lean
flock "$HOME/.complexity-loop-build.lock" lean -j2 \
  -o .lake/build/lib/lean/R39Independent.olean R39Independent.lean
```

## Public guide verification and audit

[PathEvidence.lean](../../ComplexityDocs/Verification/PathEvidence.lean)
retains the program, four proofs and both missing-premise checks under
`ComplexityDocs.Verification.PathEvidence`. Direct WSL compilation with
`lean -j2` in the same locked scratch passed without Lean warnings.
Both rejection checks passed. A separate locked `lean -j2 --stdin` import
of `docs.ComplexityDocs.Verification.PathEvidence` checked `#print axioms`
for each theorem. All four use `propext` and `Quot.sound`. Only `late`,
`projected` and `exposed` also use `Classical.choice`. No other axioms
were reported. The check covered this module alone.

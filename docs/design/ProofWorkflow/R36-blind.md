# R36 independent review · adjacent address selection

## Frozen before first application

Select the next cell below a cut and the previous cell otherwise.
Check the selected address and the current address against the exclusive
capacity. The cut can equal the position. The strict cut bound gives
room for the successor, and positivity prevents subtraction at zero.
The second proof is indexed by the first record's position. Keep the
second goal live while solving the first. Use ordinary Lean arithmetic.

Compare bare arithmetic, explicit projections and destructive elimination
of both records before splitting goals. The last is the strongest compact
baseline here. Also check a single shared introduction before splitting
goals with the new API. Controls cover missing capacity, a conditional
capacity, a nested data record, and sibling isolation. No extra facts or
changes to the target after freeze.

```lean
import Complexity.Language.Tactic.Observations

namespace Adjacent

variable {base n cap : Nat}

structure Window (n : Nat) where
  pos : Nat
  cut : Nat
  positive : 0 < cut
  inside : cut < n

structure Fit (base n cap pos : Nat) : Prop where
  valid : pos < n
  space : base + n ≤ cap

example
    (w : Window n) (h : Fit base n cap w.pos) :
    (if w.pos < w.cut then base + w.pos + 1 else base + w.pos - 1) < cap ∧
    base + w.pos < cap := by
  fail_if_success (constructor <;> (try split) <;> omega)
  have := w.positive
  have := w.inside
  have := h.valid
  have := h.space
  constructor <;> (try split) <;> omega

example
    (w : Window n) (h : Fit base n cap w.pos) :
    (if w.pos < w.cut then base + w.pos + 1 else base + w.pos - 1) < cap ∧
    base + w.pos < cap := by
  cases w
  cases h
  fail_if_success (constructor <;> (try split) <;> omega)
  dsimp at *
  constructor <;> (try split) <;> omega

structure Packet (base n cap : Nat) where
  w : Window n
  fit : Fit base n cap w.pos

example (w : Window n) (hv : w.pos < n) (hc : base + n ≤ cap) :
    base + w.pos < cap := by
  omega

end Adjacent
```

## Baseline run

The first extraction left the opening fence and failed at the import.
Removing both fences exposed the first proof failure. Bare arithmetic
failed as expected. After both cases, omega treated the reconstructed
window's cut projection and the cut variable separately. The guarded
replay retains that failure. Adding `dsimp at *` passed. Positivity is
irrelevant to the upper bound with truncated subtraction. Before using
the driver, strengthen the comparison by unpacking just Fit and taking
only the inside projection.

```lean
namespace Adjacent
variable {base n cap : Nat}

example
    (w : Window n) (h : Fit base n cap w.pos) :
    (if w.pos < w.cut then base + w.pos + 1 else base + w.pos - 1) < cap ∧
    base + w.pos < cap := by
  cases h
  have := w.inside
  constructor <;> (try split) <;> omega

end Adjacent
```

## Frozen replay

The mixed baseline passed before the first driver invocation.

```lean
namespace Adjacent
variable {base n cap : Nat}

example
    (w : Window n) (h : Fit base n cap w.pos) :
    (if w.pos < w.cut then base + w.pos + 1 else base + w.pos - 1) < cap ∧
    base + w.pos < cap := by
  with_observations [w, h] => constructor <;> (try split) <;> omega

example
    (w : Window n) (h : Fit base n cap w.pos) :
    (if w.pos < w.cut then base + w.pos + 1 else base + w.pos - 1) < cap ∧
    base + w.pos < cap := by
  constructor
  with_observations [w, h] => split <;> omega
  fail_if_success omega
  fail_if_success (have : base + n ≤ cap := by assumption)
  fail_if_success (have : w.pos < n := by assumption)
  fail_if_success (have : w.cut < n := by assumption)
  with_observations [h] => omega

example (w : Window n) (hv : w.pos < n) (P : Prop)
    (conditional : P → base + n ≤ cap) (hp : P) :
    base + w.pos < cap := by
  fail_if_success (with_observations [w, hv] => omega)
  fail_if_success (with_observations [w, hv, conditional] => omega)
  with_observations [conditional hp] => omega

example (p : Packet base n cap) : base + p.w.pos < cap := by
  fail_if_success (with_observations [p] => omega)
  have : Fit base n cap p.w.pos := by
    with_observations [p] => assumption
  with_observations [p.fit] => omega
end Adjacent
```

## Results

Two additional checks separate branch persistence from sibling leakage
and remove the antecedent entirely from the negative context.

```lean
namespace Adjacent
variable {base n cap : Nat}

example
    (w : Window n) (h : Fit base n cap w.pos) :
    (if w.pos < w.cut then base + w.pos + 1 else base + w.pos - 1) < cap ∧
    base + w.pos < cap := by
  constructor
  with_observations [w, h] => split
  · omega
  · omega
  fail_if_success (have : 0 < w.cut := by assumption)
  fail_if_success omega
  with_observations [h] => omega

example (w : Window n) (hv : w.pos < n) (P : Prop)
    (conditional : P → base + n ≤ cap) :
    base + w.pos < cap ∨ ¬P := by
  fail_if_success (left; with_observations [w, conditional] => omega)
  by_cases hp : P
  · left
    with_observations [conditional hp] => omega
  · exact Or.inr hp

end Adjacent
```

## Accounting

All 10 examples passed together, including 12 guarded failures. The
first driver replay and both additional checks passed on first use.
Counts below cover the identical two-conjunct target only, excluding
diagnostic guards. Each completed proof discharges three arithmetic
leaves, with zero private adapters and zero final goals.

| Proof | Hint expressions | Projection commands | Record cases | Extra normalization |
| --- | ---: | ---: | ---: | ---: |
| Explicit fields | 0 | 4 | 0 | 0 |
| Both records | 0 | 0 | 2 | 1 |
| Best mixed baseline | 0 | 1 | 1 | 0 |
| Shared introduction | 2 | 0 | 0 | 0 |
| Separate siblings | 3 | 0 | 0 | 0 |

The shared form replaces two setup commands with one wrapper and
still names two inputs. Separate siblings repeat h. Wrapping split
alone left two children solvable by omega and one pre-existing sibling
requiring fresh evidence. The sibling probes check individual fields
as well as arithmetic. Packet exposes Fit to assumption, but omega
needs an explicit selection of the nested proof. The conditional needs
application here even when P is available. Guarded failures measure
these scripts only. Other solvers could exploit more context.

Authors still supply the cut, validity, capacity and branch argument.
The upper bound alone permits truncated subtraction. A next check
would prove membership in the original segment, including its lower
endpoint, then test a consumer of actual heap observations. This
arithmetic review establishes no memory frame, word fit, termination
or execution cost. Its focus within the 25/25/20/15/10/5 allocation
is reuse of evidence and diagnostic boundaries.

## Reproduction

From the library root in WSL, sync the frozen cache once, then run the
remaining commands after each log edit. The first failed extraction
omitted the opening-fence deletion in the second sed. The original
failed two-cases proof is recovered by removing its guard and dsimp.

```bash
set -eu
dst="$HOME/complexity-loop-night/agents/r36-blind"
(cd "$dst" && rsync -a "$HOME/complexity-loop-night/driver36a/.lake/" .lake/)
f=docs/design/ProofWorkflow/R36-blind.md
rsync -aR "$f" "$dst/"
cd "$dst"
sed -n '/^```lean$/,/^```$/p' "$f" | sed -e '/^```lean$/d' -e '/^```$/d' > Blind.lean
export LEAN_NUM_THREADS=1
export LEAN_PATH="$(lake env printenv LEAN_PATH)"
mkdir -p .lake/build/lib/lean
flock "$HOME/.complexity-loop-build.lock" lean -j2 -o .lake/build/lib/lean/Blind.olean Blind.lean
```

Independent review and proofs by Codex.

# R31 state author

## Fixed design

Use R29 C first. Vary only the tactic entry on replay. Keep the public
source frontend and a successful returned execution at an arbitrary cursor.
In restore, two locals intervene between the mutable binding and its
first update. Adding the displacement back to truncated subtraction fits
by the two input bounds. Adding it to the stale original need not fit.
The final subtraction also demands the saved copy. In echo, update the
outer binding under a local, write, then load through the actual successor
heap with no initial contents assumption. In offset, withhold increment
headroom. In sample, read at a second arbitrary index, so a hit is possible
but cannot be presumed. Use delayed proofs only after the pass. Print
every residual and require the missing arithmetic goal or a loaded-word
bound from a successful read. No guard catches exceptions.

```lean
import Complexity.Language.Syntax
import Complexity.Computability.Ram.Compiler.Language.Arena.ReadRange
import Complexity.Computability.Ram.Compiler.Language.Arena.PathTactic
import Mathlib.Util.CountHeartbeats

namespace Complexity.Language.R31State
open Ram.LanguageCompiler

source_program LocalState where
  def restore (top : Nat) (shift : Nat) : Nat := do
    let mut current := top
    let saved := current
    let delta := shift
    current := current - delta
    current := current + delta
    return saved - current

source_program Store where
  def echo (xs : Buffer Nat) (i : Nat) (value : Nat) : Nat := do
    let mut cell := value
    let pos := i
    cell := cell - pos
    xs.set pos cell
    let actual ← xs.get i
    return actual

source_program Increment where
  def offset (base : Nat) : Nat := do
    let mut total := base
    let step := 1
    total := total + step
    return base

source_program OtherCell where
  def sample (xs : Buffer Nat) (i : Nat) (j : Nat) (value : Nat) : Nat := do
    let mut cell := value
    let pos := i
    cell := cell - pos
    xs.set pos cell
    let actual ← xs.get j
    return actual

variable {w limit depth cursor out : Nat} {heap : Heap}

#count_heartbeats in
theorem restoreReady {top shift : Nat} {finish : State [.nat, .nat]}
    (ht : top < 2 ^ w) (hs : shift < 2 ^ w)
    (run : Exec LocalState.program LocalState.restoreBody
      ⟨LocalState.restore_args top shift, heap⟩ finish (.returned out)) :
    ArenaReady run w limit depth cursor cursor := by
  #count_heartbeats arena_path

#print axioms restoreReady

#count_heartbeats in
theorem echoReady {xs : Buffer .nat} {i value : Nat}
    {finish : State [.buffer .nat, .nat, .nat]}
    (hl : xs.length < 2 ^ w) (hi : i < 2 ^ w) (hv : value < 2 ^ w)
    (run : Exec Store.program Store.echoBody
      ⟨Store.echo_args xs i value, heap⟩ finish (.returned out)) :
    ArenaReady run w limit depth cursor cursor := by
  #count_heartbeats arena_path

#print axioms echoReady

#count_heartbeats in
theorem offsetResidual {base : Nat} {finish : State [.nat]}
    (hw : 0 < w) (hb : base < 2 ^ w)
    (later : Unit → base + 1 < 2 ^ w)
    (run : Exec Increment.program Increment.offsetBody
      ⟨Increment.offset_args base, heap⟩ finish (.returned out)) :
    ArenaReady run w limit depth cursor cursor := by
  #count_heartbeats arena_path
  trace_state
  change base + 1 < 2 ^ w
  exact later ()

#print axioms offsetResidual

#count_heartbeats in
theorem sampleResidual {xs : Buffer .nat} {i j value : Nat}
    {finish : State [.buffer .nat, .nat, .nat, .nat]}
    (hl : xs.length < 2 ^ w) (hi : i < 2 ^ w) (hv : value < 2 ^ w)
    (later : Unit → ∀ (h : Heap) (z : Nat),
      heap.write xs i (value - i) = .ok h → h.read xs j = .ok z → z < 2 ^ w)
    (run : Exec OtherCell.program OtherCell.sampleBody
      ⟨OtherCell.sample_args xs i j value, heap⟩ finish (.returned out)) :
    ArenaReady run w limit depth cursor cursor := by
  #count_heartbeats arena_path
  trace_state
  all_goals apply later () _ _ <;> assumption

#print axioms sampleResidual
end Complexity.Language.R31State
```

## Reproduction

Run in WSL from the standalone library with the assigned R29 C scratch
initially populated. The final sync advances that cache to driver31a.
The negative runs deliberately exit 1. The filter deletes the two delayed
premises, closing tactics, residual prints and corresponding axiom queries.
All four programs and both positive proofs stay in the stream.

```bash
set -eu -o pipefail
dst="$HOME/complexity-loop-night/agents/r31-state"
f=docs/design/ProofWorkflow/R31-state.md
rsync -aR "$f" "$dst/"
cd "$dst"
export LEAN_NUM_THREADS=1 LEAN_PATH="$(lake env printenv LEAN_PATH)"
fixed_source() { sed -n 19,112p "$f"; }
without_evidence() { sed -e 69d -e 74,78d -e 84,85d -e 90,93d; }
check_state() {
  flock "$HOME/.complexity-loop-second.lock" /usr/bin/time -p lean -j2 "$@" --stdin
}
fixed_source | check_state
fixed_source | without_evidence | check_state || test "$?" -eq 1
rsync -a "$HOME/complexity-loop-night/driver31a/.lake/" .lake/
replay_source() { fixed_source | sed 's/arena_path/arena_path +reduceBindings/g'; }
replay_source | check_state
replay_source | without_evidence | check_state || test "$?" -eq 1
replay_source | check_state -Dtrace.Complexity.arenaPath=true | grep binding
```

## Engineering log

The first Lean invocation (5.30 s) rejected grouped source parameters
`(top shift : Nat)`, `(i value : Nat)` and `(i j value : Nat)` at stdin
10:18, 19:31 and 35:33 with “unexpected identifier; expected ':'”.
Only offset elaborated (974986 raw, one increment goal). Splitting those
binders individually was the only source repair. The complete block above
was frozen before copying driver31a. An initial duplicate directory change
and a malformed stdin switch in a negative command failed before elaboration
and are excluded. No depth or heartbeat limit changes.

Raw tactic counts come from the inner mathlib `#count_heartbeats`.
The outer command reports 60, 77, 76, 119 in both complete runs and
does not measure the same work. Elapsed seconds cover one whole Lean
process including imports, excluding lock wait, setup and copying.

| Tactic | R29 C | driver31a | R29 C without evidence | driver31a without evidence |
| --- | ---: | ---: | ---: | ---: |
| restore | 3154923 | 2047406 | 3154923 | 2047406 |
| echo | 3098084 | 2266599 | 3098084 | 2266599 |
| offset | 969017 | 1039769 | 957525 | 1028291 |
| sample | 4803014 | 3331345 | 4848922 | 3363027 |
| Whole file seconds | 7.70 | 9.33 | 6.99 | 8.12 |
| Exit | 0 | 0 | 1 | 1 |

Both complete runs checked all four proofs. Both axiom reports give
`propext` and `Quot.sound` throughout, plus `Classical.choice` for echo
only. The first frozen replay needed no repairs. A separate diagnostic
run (8.62 s) emitted 23 `[Complexity.arenaPath] binding` entries.
Three tactic counts fell, while offset grew and both single elapsed
comparisons increased. These observations do not establish a wall-time
improvement or a general threshold for enabling the option.

Both passes closed restore and echo directly. Both negative runs without
evidence reported exactly two unsolved-goal errors at stdin 71:50 and
80:50. The goals match the complete runs before manual discharge.

* Offset needs `base + 1 < 2 ^ w` once, even though the function returns
  the unchanged base. A maximal base fits but its successor does not.
* Sample needs `z < 2 ^ w` twice, for the read and return. Each context
  retains `heap.write xs i (value - i) = .ok h`, `h.read xs j = .ok z`,
  both index bounds and object-count preservation. The checked store
  alone gives no bound on an untouched cell. The replay shortens the
  stored-value evidence to locals built with `cons i`, `cons value`
  and `set … (value - i)`. It preserves the successor heap. No failed
  range obligation becomes a hypothesis.

The API change tested is opt-in `arena_path +reduceBindings`. Neither
positive needs a private adapter, manual lookup rewriting or a frame
lemma. No author premise or proof step disappeared on replay. Successful
execution, input ranges and the two missing safety facts remain supplied.
The delayed sample premise is a direct conditional bound, not a derivation
from an initial content invariant. These checks establish readiness only.
They do not prove termination, exact output, a general heap frame or cost.
Next check whether a single explicit read-range proof can serve both
sample leaves after discharge while keeping the unsupported case open.

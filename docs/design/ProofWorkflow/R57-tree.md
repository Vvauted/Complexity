# R57. Replaying recursive splay paths

## Scope

The tree proof author isolated one original theorem per WSL check under
the exclusive slot 2 lock. Each scratch module imports the public
prerequisites and changes only the program evaluation subproofs.
The representation, disjointness, search, rotation and frame arguments
remain in place. The initial review used scratch only. The subsequent
authorized migration is recorded below. Resource settings stayed unchanged.

## What blocks a short simplification

In both branches of `AccessResult.zig_zag_left`, after
`rw [Implementation.splay_eq]`, both `simp [source_eval, *]` and
`simp (disch := omega) [source_eval, *]` left the following target
prefix with `childLtQuery : key y < query` in scope.

```text
⊢ (if query < key y then
        StateT.bind (left.readM y)
          (ExceptT.bindCont fun grandchild =>
            StateT.bind (Implementation.splay keys left right grandchild query)
```

Adding only `Nat.not_lt_of_ge childLtQuery.le` reached the recursive
call. In the empty branch the fact and target prefix were

```text
recEval :
  Implementation.splay keys left right (root Tree.nil) query heap =
    Part.some (Except.ok (root Tree.nil), afterRecursive)
⊢ ((Implementation.splay keys left right 0 query heap).bind fun __discr =>
```

The nonempty branch showed the corresponding open-tree mismatch.

```text
recEval :
  Implementation.splay keys left right (root inner) query heap =
    Part.some (Except.ok (root (Tree.node x b c)), afterRecursive)
⊢ ((Implementation.splay keys left right
          (match inner with
          | Tree.nil => 0
          | Tree.node id a a_1 => id)
          query heap).bind
```

Here `BufferTree.root` is a simp definition. The target reduced before
the local equation could match. The nonempty link also uses a rotated
root and the actual heap returned by the child rotation.

```text
childRotation : Implementation.rotateLeft left right y afterUpdate = Part.some (Except.ok x, afterChild)
rootUpdate : afterChild.write left z (root (Tree.node y a (Tree.node x b c)).rotateLeft) = Except.ok afterRootUpdate
rootRotation : Implementation.rotateRight left right z afterRootUpdate = Part.some (Except.ok x, finish)
```

## Checked standard Lean proof

Both branches of each theorem passed with the following recipe. In
the evaluation subgoal alone, normalize the indicated facts, rewrite
`Implementation.splay_eq` once, then run `simp [source_eval, *]` with
the indicated extra arguments.

| Theorem | Local normalization | Extra simp arguments |
| --- | --- | --- |
| `zig_zig_left` | `simp only [root] at *` | None |
| `zig_zig_right` | `simp only [root] at *` | `Nat.not_lt_of_ge rootLt.le` |
| `zig_zag_left` | `simp only [root] at recEval update` in the empty case | `Nat.not_lt_of_ge childLtQuery.le` |
| `zig_zag_right` | `simp only [root] at recEval update` in the empty case | `Nat.not_lt_of_ge rootLt.le` and `Nat.not_lt_of_ge queryLtChild.le` |

For nonempty zig-zag cases keep the same comparison arguments and
normalize the rotated parent store as well. The full right-going
evaluation proof is

```lean
    · simp only [Tree.rotateRight_node, root] at recEval update rootUpdate
      rw [Implementation.splay_eq]
      simp [source_eval, *, Nat.not_lt_of_ge rootLt.le, Nat.not_lt_of_ge queryLtChild.le]
```

The left-going version uses `Tree.rotateLeft_node` instead. The
chronological list of reads, recursive results, stores and rotations
does not need to be restated. The actual intermediate heaps in those
equations direct rewriting. None of these proofs unfolds a recursive
call to obtain its result.

## Failures and controls

On `zig_zag_right` the plain empty-case attempt and the nonempty
attempt with `(disch := omega)` both failed to close after local
normalization. Adding `if_neg` with that discharger timed out at
`isDefEq` in the nonempty case, even in a fresh run without the
earlier attempts. No simplifier loop was established. The explicit
comparison proof passed at the original settings.

In `zig_zag_left`, dropping `recEval` or `update` in the empty case
prevented closure. In the nonempty case, generalizing `afterChild` to
an unrelated heap in `rootUpdate` disconnected the store and prevented
closure. Clearing `xNonzero` independently prevented closure. In
`zig_zig_left`, removing `readRemaining` in the empty case or
`secondRotation` in the nonempty case failed. In `zig_zig_right`,
omitting the reverse comparison from the simp list failed in both
cases. Each negative control was paired with success on the intact
path. These controls concern direct simplification with the supplied
facts. They do not imply that a deleted fact cannot be proved again
from the representation.

## Narrow inference and recommendation

Both zig-zag theorems also passed with no named path facts or explicit
comparison terms in the simplifier. For the nonempty left-going case
the complete evaluation subproof was

```lean
    · simp only [Tree.rotateLeft_node, root] at *
      rw [Implementation.splay_eq]
      simp (disch := apply Nat.not_lt_of_ge; apply Nat.le_of_lt; assumption)
        [source_eval, *, if_neg]
```

Use `Tree.rotateRight_node` for nonempty right-going descent and only
`[root]` for either empty case. The normalization is confined to this
subgoal. The discharger asks for the opposite strict inequality already
in context. It cannot discover a missing comparison or the contents of
a different heap. The proof author must still project the node reads,
justify nonzero roots, obtain the recursive equation and establish each
actual store and rotation.

Standard Lean suffices for the initial goal of avoiding a chronological
list of facts. The narrow variant works for both directions, and explicit
order terms are also practical for these paths. Each successful isolated
`lean -j2 Descent.lean` check used the pinned public path and
`LEAN_NUM_THREADS=1`. Scratch `#print axioms` reported only
`propext`, `Classical.choice` and `Quot.sound` for each of the four
theorems. These were focused theorem checks, with no shared build.

## Public Replay check and migration

The additional criterion was to avoid even the prior normalization of
local facts and the explicit order discharger. Using the public
`Complexity.Language.Eval.Replay` import, each of the eight evaluation
subproofs closed with the same line.

```lean
    · source_replay Implementation.splay_eq
```

Each scratch subset preserved the complete original theorem and both
cases of the recursive result. No preliminary `simp`, observation hints,
comparison lemmas or extra rotation rules were used in the evaluation
subproofs. The ordinary recipe above remains available. Replay handles
the mismatch between normalized targets and local effect equations and
selects the comparisons from context. The algorithmic facts still come
from the author. In particular the existing simplification of `firstRep`
in `zig_zig_right` belongs to the representation proof and remains in
place. The mathematical search and rotation arguments are unchanged.

The following separate scratch attempts used `fail_if_success` with
the same replay command, followed by successful replay with the original
evidence. Each omission or disconnection was tested independently.

| Original theorem | Empty return | Nonempty return |
| --- | --- | --- |
| `zig_zig_left` | Remove `readRemaining` | Remove `secondRotation` |
| `zig_zag_left` | Remove `recEval` or `update` | Remove `xNonzero` or replace `afterChild` in `rootUpdate` by an unrelated heap |
| `zig_zig_right` | Remove `rootLt` | Remove `childLt` |
| `zig_zag_right` | Remove `queryLtChild` | Replace `afterRecursive` in `update` by an unrelated heap or remove `rootRotation` |

All controls passed. The migrated files were compared against their
original text with just the import and evaluation subproofs replaced.
The complete `CorrectnessLeft.lean` and `CorrectnessRight.lean` then
passed separately in isolated WSL using the public pinned path, the
exclusive slot 2 lock, `LEAN_NUM_THREADS=1` and `lean -j2`. No Lean
warnings or replay failures occurred. Scratch `#print axioms` in the
focused proofs, controls and full modules reported only `propext`,
`Classical.choice` and `Quot.sound` for all four theorems. These checks
do not cover arbitrary hidden observations or establish an unrelated
source equation without the required path evidence.

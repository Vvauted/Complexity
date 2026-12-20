# R44. Ordinary-tree splay with separate resource proofs

Only the current three-file integration path fits under 100 proof lines.
The full local proof of `Complexity.Language.Examples.Splay.Complete.splay_tree`
reaches 1,241. This controlled comparison uses the public library at
`7146672` throughout. It does not reconstruct an earlier repository-wide
baseline or measure the effect of every automation pass.

| Compiled module | History and space | Recursive bounds | Theorems | Header only | Body | Total | Integration body |
| --- | --- | --- | ---: | ---: | ---: | ---: | ---: |
| H0 `Separate` | R41 | Archived separate | 99 | 434 | 1,399 | 1,833 | 139 |
| `Shorter` | R41 | Shorter separate | 99 | 434 | 1,381 | 1,815 | 139 |
| H1 `R41` | R41 | Published R38 pair | 99 | 437 | 1,282 | 1,719 | 139 |
| `Public` | Retained space evidence | Published R38 pair | 96 | 421 | 1,241 | 1,662 | 98 |

Each row comes from traversing its own compiled result. Use `Shorter` as
the stronger separate control. Pairing saves 99 body lines and 96 lines
including headers with history held fixed. Retaining space evidence saves
another 41 body lines and 57 including headers. The full difference from
`Shorter` to `Public` is 140 body lines or 153 including headers.
Even the three reached Public integration declarations occupy 164 lines
with headers, compared with 221 for each old-space path.
The 25/25/20/15/10/5 planning reference places this audit under evidence
reuse and call composition. The assignment fixes the consumer and library.

## Frozen inputs and proposition

Windows Git supplied the unmodified trio with
`git show 2b172ec:Examples/Language/Splay/Complete/Execution.lean` and the
same command for `Space` and `Result`. I repeated the export at `7146672`.
The scratch directories named for these revisions preserve the blobs.
`prepare.py` combined the module bodies in dependency order, keeping the
original namespace boundaries, header and docs. It hoisted and deduplicated
imports and removed the two imports supplied by the combined bodies.
The public order starts with Space. Neither old version imports current
Complete.Execution, Complete.Space or Complete.Result. No proof adapter
was added. Each standalone module ends with `#print axioms`.

The proof-free signatures match byte for byte after extracting from
`theorem splay_tree` to the proof delimiter. Each Check module also
elaborated an anonymous example with the public signature using
`splay_tree t qs ordered`. The only arguments are the ordinary tree, query
list and strict inorder ordering. No added or omitted variables, nonempty
premise, fixed word size or extra resource hypothesis. The result includes
the empty tree and every width at least the chosen threshold. It retains
the same numbering, input, capacity, decoded answers, ordered histories,
two instruction bounds and distinct-address bounds for that history.
The definitions of `returnedKey` and `accesses` match literally. The latter
precedes the section's explicit inclusion of input, capacity and fit
proofs. That inclusion ends before Result. Only the module prefix of
private `measured_below` differs between H0 and H1. Its type and body
are identical. No renaming of public constants or conversion lemma was
needed.

## Dependency and line audit

The Check modules follow constants in types and values starting at the
exported theorem, restricting traversal to names containing `Splay`.
The source pass matches reached theorems in `Examples/Language/Splay/`
and `Examples/Language/SplayWorkDepth.lean` by namespace, including
private declarations once. It counts physical proof lines after
`:= by` or `:=`, counting inline proof terms as one. It excludes
statements, definitions, generated equations, structure projections,
compiler and general library proofs, compatibility-only results and
scratch checks. This measures local proof text, not total implementation
size, checking time or a minimal possible proof. The range files give
file, name, declaration start and end, first proof line and body count.

H0 changes just Execution 67–70 and Space 88 in the H1 sources. The first
site passes the original depth and cost results to the same launch.
The second needs depth alone to reconstruct the recorded execution.
The deleted local pair binding offsets the extra argument line.
The original joint import remains in both, but H0 never reaches its
theorem. Both use the same nil and rotation proofs and node-count bound.

| Reached only on one side | Source and declaration lines | Proof lines |
| --- | --- | ---: |
| H0 `local_allowance`, `layer_allowance`, `recursive_layer_le` | Cost 86–88, 90–93, 95–106 | 1 + 3 + 8 |
| H0 `splay_costBound_at` | Cost 118–276 | 155 |
| H0 `splay_depthBound_at` | Depth 63–186 | 121 |
| H1 `rightPair`, `leftPair`, `layerRoom`, `recursiveRoom` | SplayWorkDepth 21–24, 26–29, 32–39, 41–48 | 1 + 1 + 5 + 4 |
| H1 `splay_workDepth_at` | SplayWorkDepth 52–215 | 160 |

The two sets contribute 288 and 171 lines. The named cost and depth
projection wrappers at SplayWorkDepth 218–222 and 225–228 are unreachable.
The launch uses the fields directly. H1 and Public use the same pair.

## Reconstructed shorter control

I followed [the R38 shorter control](R38-history.md#checked-shorter-control-and-counts)
on the frozen Cost and Depth sources. Cost loses only the unused
`all_goals trivial` at 210 and 267. Depth loses the four local descent
blocks at 101–104, 116–119, 150–153 and 165–168. At the final goals on
original lines 110, 126, 159 and 175, each `omega` becomes
`simp only [splayDepthBound, Tree.height]; omega`. No other compaction.
The existing options and the three private cost lemmas are retained.
The scratch namespace `Splay.Shorter` distinguishes these declarations
from the imported originals. Only the two launch arguments and the
history reconstruction's depth argument select that namespace. The
result signature is unchanged. The compiled traversal reaches both
shortened theorems and all three copied helpers, neither archived
induction nor the joint induction. No bridge lemma is involved.

| Shorter.lean declaration | Lines | Header only | Body | Total |
| --- | --- | ---: | ---: | ---: |
| Private `local_allowance` | 27–29 | 2 | 1 | 3 |
| Private `layer_allowance` | 31–34 | 1 | 3 | 4 |
| Private `recursive_layer_le` | 36–47 | 4 | 8 | 12 |
| `splay_costBound_at` | 59–215 | 4 | 153 | 157 |
| `splay_depthBound_at` | 222–329 | 3 | 105 | 108 |
| Total | | 14 | 270 | 284 |

This reproduces the R38 control. The published joint dependencies in
this audit cost 171 body lines and 17 header-only lines. The historical
comparison also counted projection declarations and used an earlier
joint script. The full current comparison charges only reached proofs.

| Private subset already included above | Theorems | Header only | Body | Total |
| --- | ---: | ---: | ---: | ---: |
| Separate and Shorter, each | 20 | 72 | 100 | 172 |
| R41 | 21 | 78 | 99 | 177 |
| Public | 20 | 65 | 89 | 154 |

Lines shared by a statement and inline proof count once in the body.
There are two such lines in the paired paths and three in each separate
path including `local_allowance`. Thus the header-only column excludes
these mixed lines. The declaration total counts each physical line once.

## Integration paths

| Integration declaration | H0 and H1 range | Public range | Reached lines old / public |
| --- | --- | --- | ---: |
| Execution `run` or `run_with_space` | 25–113 | 26–117 | 67 / 69 |
| Space private `measured_below` | 23–45 | absent | 10 / 0 |
| Space `accesses_below` | 71–98 | 46–73 | 26 / 0 |
| Space `accesses_card_le` | 101–108 | 76–83 | 6 / 0 |
| Result `returnedKey_eq_query` | 35–48 | 34–47 | 7 / 7 |
| Result `splay_tree` | 54–112 | 53–110 | 23 / 22 |

The old path additionally reaches the generated `SplayRunHistory.run`
projection. Public carries the launch witness through the chain and
uses its cardinality result. Its compatibility `run` at Execution 122–147
and both Space theorems add 36 lines if counting all three files.
All versions still need representation and separation, source totality,
argument ranges, capacity, recursive progress, both price inequalities,
ordering, decoding and amortized potential mathematics.

## Validation and reproduction

The isolated WSL directory is
`/home/vvauted/complexity-loop-night/agents/r44-contrast`.
Each of `Separate.olean`, `Shorter.olean`, `R41.olean` and `Public.olean` exports the same
name. Load them separately. The following commands reproduce the checks
from the preserved scratch inputs.

```bash
set -eu
dst="$HOME/complexity-loop-night/agents/r44-contrast"
cd "$HOME/complexity-loop-night"
export LEAN_NUM_THREADS=1 LEAN_PATH="$(lake env printenv LEAN_PATH)"
cd "$dst"
python3 short.py
for f in R41 Separate Public Shorter; do
  flock "$HOME/.complexity-loop-second.lock" lean -j2 -o "$f.olean" "$f.lean" > "$f.log" 2>&1
done
export LEAN_PATH="$dst:$LEAN_PATH"
for f in CheckPublic CheckR41 CheckSeparate CheckShorter; do
  flock "$HOME/.complexity-loop-second.lock" lean -j2 "$f.lean" > "$f.log" 2>&1
  grep "dep " "$f.log" | sort -u > "$f.deps"
done
cmp Public.statement R41.statement
cmp Public.statement Separate.statement
python3 ranges.py > counts.txt
python3 headers.py > headers.log
```

All four compiles succeeded. Each reported exactly `propext`,
`Classical.choice` and `Quot.sound`. Both signature comparisons, the
`short.py` public signature assertion and all four anonymous examples
succeeded. `Cost.diff` and `Depth.diff` preserve the source edits.
`Shorter.lean` is the compiled combined input. The two full shortened
source copies are diff references. The `*.fullranges` and `*.headers`
files record the individual declarations for all four audits.
The initial dependency probe used unavailable
ConstantInfo fields. Its error remains in `first.log`. The corrected probe
matches theorem information and folds over expressions. The first range
parser missed two inline terms, and a generated retry had a quoting error.
The final pass reports both one-line terms explicitly, `Access.of_trace`
and `SplayTrace.rank_eq_of_numLeaves_eq`. The frozen inputs, two-hunk
`projection.diff`, logs, dependency lists, counts and ranges remain in
scratch. No shared build or public Lean edit was made.

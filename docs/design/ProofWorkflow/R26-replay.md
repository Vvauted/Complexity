# R26 application replay · SegmentBeats storage

After revision C froze, the original and the first direct replay of
`Examples/Language/SegmentBeats/Representation/Storage.lean` both passed
serial `lean -j2` checks under the shared WSL lock in `r26-independent`.
The scratch automation module matched `driver26c`. Both runs reported only
`propext`, `Classical.choice` and `Quot.sound` for each theorem. No read
goal failed. The library and example sources were untouched.

| Explicit work in the proof bodies | Row.push before → C | Row.pull before → C |
| --- | ---: | ---: |
| Disjoint transports | 12 → 0 | 24 → 0 |
| Same view, different row (`away`) | 2 → 0 | 4 → 0 |
| Direct readbacks (`read_write`) | 2 → 0 | 4 → 0 |
| Write witnesses (`write_exists_of_read`) | 2 → 2 | 4 → 4 |
| Manual `rw` commands | 6 → 0 | 10 → 2 |
| Nonblank lines after `:= by` | 13 → 7 | 30 → 19 |

Eleven tactic sites closed 20 reads. Four justify subsequent writes, eight
describe the updated rows and eight preserve other rows. The author still
states the four intermediate read targets, supplies separation and row
facts, and constructs each write and execution witness. Only the second
maximum and count rewrites from `merge_fields` remain. The hypotheses,
write order and values, arithmetic and domain proofs are unchanged.

Proof bodies total 43 → 26 lines with zero new wrappers. Including
`open Heap in`, theorem headers and the unchanged four-line private
`away` declaration gives 59 → 42 lines. The replay no longer calls
`away`. These counts exclude the one additional import and diagnostic
commands.

## Reproduction

In a scratch copy add `import Complexity.Language.Heap.Automation` after
the frame import. Replace only the bodies following the two `:= by`
headers with the fragments below. Leave all other declarations in place.

### Row.push

```lean
  obtain ⟨k, w⟩ := write_exists_of_read r.mx (min a.top c)
  obtain ⟨f, z⟩ := write_exists_of_read
    (show k.read t.sm p = .ok a.total by heap_frame using [sep, r]) (a.push c).total
  refine ⟨f, .mk r.mx r.cnt r.sm mx cnt sm prod w z, ?_, ?_⟩
  · constructor <;> heap_frame using [sep, r]
  intro q b ne h
  constructor <;> heap_frame using [sep, h]
```

### Row.pull

```lean
  obtain ⟨k, w⟩ := write_exists_of_read old.sm (a.total + b.total)
  obtain ⟨m, z⟩ := write_exists_of_read
    (show k.read t.mx p = .ok s.top by heap_frame using [sep, old]) (max a.top b.top)
  obtain ⟨n, j⟩ := write_exists_of_read
    (show m.read t.snd p = .ok s.second by heap_frame using [sep, old])
    (runnerUp a.top b.top a.second b.second)
  obtain ⟨f, k'⟩ := write_exists_of_read
    (show n.read t.cnt p = .ok s.count by heap_frame using [sep, old])
    (multiplicity a.top b.top a.count b.count)
  refine ⟨f, .mk l.mx r.mx l.snd r.snd l.cnt r.cnt x y u v counts sum w z j k', ?_, ?_⟩
  · constructor
    · heap_frame using [sep]
    · rw [(merge_fields a b).1]
      heap_frame using [sep]
    · rw [(merge_fields a b).2]
      heap_frame
    · heap_frame using [sep]
  intro q d ne h
  constructor <;> heap_frame using [sep, h]
```

Append these checks after the namespace closes in both scratch copies.

```lean
#print axioms Complexity.Examples.SegmentBeats.Row.push
#print axioms Complexity.Examples.SegmentBeats.Row.pull
```

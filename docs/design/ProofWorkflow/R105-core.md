# R105 Registered input audit

Work stopped after inspection. No `Program.InputFacts` module was created.
The signatures below are design notes only. No Lean check or axiom audit
was run for these proposals.

## Existing evidence

* `Program.ArrayRead` already uses `Input.represented a` for the bare
  array's head contents. The `Input.arrayNat` instance supplies
  `Language.ArrayFunction.inputBuffer_contents`. The `RamInput.arrayNat`
  instance uses the array itself as its words, so `width_base admitted`
  provides the width premise of `Ram.LanguageCompiler.ArrayFunction.size_lt_word`
  and `cell_lt_word`. `arrayPrefix_contents` and `arrayPrefix_ranges`
  cover an array paired with a tail.
* `Program.ArrayInputResources` supplies `width_extraBit large admitted`.
  `Examples.Language.PeakResources` derives the bound for the literal two
  by monotonicity of powers from this extra bit.
* `RamInput.natProd` keeps the tail cursor and prepends the first
  component to the registered words. That gives membership for
  `RamInput.reserve_word`. Its cursor comparison remains a separate
  layout obligation. `Examples.Language.FreshReaderMeasured` discharges
  it for a pair of naturals.

## Proposed signatures only

```lean
namespace Complexity.Program

open Ram.LanguageCompiler.ArrayFunction

universe u

theorem array_contents (a : Array Nat) :
    (Input.args a).head.Contents (Input.heap a) a

theorem array_ranges {a : Array Nat} {overhead w : Nat}
    (admitted : width overhead a ≤ w) :
    a.size < 2 ^ w ∧ ∀ i (hi : i < a.size), a[i] < 2 ^ w

theorem width_two_lt {α : Type u} [Input α] [RamInput α]
    {overhead w : Nat} {x : α} (large : 1 ≤ overhead)
    (admitted : width overhead x ≤ w) :
    2 < 2 ^ w

theorem RamInput.reserve_fst {β : Type u} [Input β] [RamInput β]
    {x : Nat × β} {overhead w : Nat} (admitted : width overhead x ≤ w)
    (small : RamInput.cursor x ≤ (RamInput.words x).size + 1) :
    RamInput.cursor x + x.1 ≤ heapLimit w

end Complexity.Program
```

The explicit arguments in order are `a`, `admitted`, `large` then
`admitted`, and `admitted` then `small`. For `Nat × Nat` the layout
premise reduces to `1 ≤ 2 + 1`. A general tail requires evidence of
the actual cursor comparison.

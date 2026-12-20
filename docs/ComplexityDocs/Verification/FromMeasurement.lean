/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Examples.Language.SuffixAutomaton.Sequence
import Complexity.Computability.Ram.Compiler.Language.Arena.Measured.FromMeasurement

/-!
# Conditional bounds from a measured suffix automaton extension

`SAM.extend` writes a fresh row and follows suffix links. It can clone a
row and redirect edges in the same buffer. An `Extension` describes the
walk, including the counts `i` of installed edges and `r` of redirects.
The observation ties its input table to the heap at this exact entry.

Use `(corePrice i r).property` for the whole statement body. The inner
loop measurement starts after the local bindings. The outer invocation
price separately accounts for function initialization, the call and halt.
-/

namespace ComplexityDocs.Verification.FromMeasurement

open Complexity.Language Complexity.Language.Examples.SuffixAutomaton
open Complexity.Language.Examples.SuffixAutomaton.Bridge Ram.LanguageCompiler

variable {xs : Buffer .nat} {h : Heap} {a out : Table} {last f b next i r : Nat}

/-- The measurement permits any limit and cursor. Specialize both to zero
for this proof. `Nat.lt_two_pow_self` supplies a local width using the
expression `4 * xs.length + 4`. These choices impose no launch policy. -/
theorem explicitBound (ext : Extension a last f b out next i r) (obs : xs.Contents h a) :
    StmtWorkDepth SAM.program SAM.extendBody
      ⟨SAM.extend_args xs last f b, h⟩ (corePrice i r).val 0 := by
  exact ArenaReturns.workDepth
    ((corePrice i r).property (limit := 0) (cursor := 0) ext obs Nat.lt_two_pow_self)

/-- Supply the extension explicitly. Its output table and returned state
identifier are absent from the statement goal. The tactic uses the
contents observation at the current heap and chooses a local width. -/
theorem extensionBound (ext : Extension a last f b out next i r) (obs : xs.Contents h a) :
    StmtWorkDepth SAM.program SAM.extendBody
      ⟨SAM.extend_args xs last f b, h⟩ (corePrice i r).val 0 := by
  fail_if_success ram_from_measurement using (corePrice i r).property
  ram_from_measurement using ((corePrice i r).property ext)

/-- At the same input, the function accounts for initialization once.
The body makes no nested calls. -/
theorem functionBound (ext : Extension a last f b out next i r) (obs : xs.Contents h a) :
    FunctionWorkDepth SAM.program SAM.extendId
      (fun args heap => args = SAM.extend_args xs last f b ∧ heap = h)
      (fun _ _ => (corePrice i r).val + 2) (fun _ _ => 0) := by
  ram_from_measurement using ((corePrice i r).property ext)

/- Changing the heap or supplying only the output table breaks the
observation needed at entry. Restore the input to check the same rule. -/
example (ext : Extension a last f b out next i r) (obs : xs.Contents h a) :
    StmtWorkDepth SAM.program SAM.extendBody
      ⟨SAM.extend_args xs last f b, h⟩ (corePrice i r).val 0 := by
  fail_if_success
    have : ∀ other : Heap, StmtWorkDepth SAM.program SAM.extendBody
        ⟨SAM.extend_args xs last f b, other⟩ (corePrice i r).val 0 := by
      intro other
      ram_from_measurement using ((corePrice i r).property ext)
  fail_if_success
    clear obs
    have : xs.Contents h out → StmtWorkDepth SAM.program SAM.extendBody
        ⟨SAM.extend_args xs last f b, h⟩ (corePrice i r).val 0 := by
      intro seen
      ram_from_measurement using ((corePrice i r).property ext)
  ram_from_measurement using ((corePrice i r).property ext)

/-- A conditional bound leaves launch obligations intact. On the first bit
the sufficient measurement inequality holds at seven bits and fails at
six. Four bits cannot even encode the length of this input view. -/
theorem narrow (obs : xs.Contents h (zeroTable 1)) (c : Bool) :
    (∃ mid fresh i r, Extension (zeroTable 1) 1 2 c.toNat mid fresh i r ∧
      StmtWorkDepth SAM.program SAM.extendBody
        ⟨SAM.extend_args xs 1 2 c.toNat, h⟩ (corePrice i r).val 0) ∧
    ¬ (4 * xs.length + 4 < 2 ^ 6) ∧
    ¬ EnvFits 4 (SAM.extend_args xs 1 2 c.toNat) := by
  have size : xs.length = 16 := by
    have eq := obs.size_eq
    simp only [zeroTable, Array.size_replicate] at eq
    exact eq.symm
  obtain ⟨mid, fresh, j, k, step, _⟩ := firstExtension (n := 1) (by decide) c
  refine ⟨⟨mid, fresh, j, k, step, ?_⟩, ?_, ?_⟩
  · fail_if_success ram_from_measurement using ((corePrice j k).property (w := 6) step)
    ram_from_measurement using ((corePrice j k).property (w := 7) step)
  · rw [size]; decide
  · intro fit
    have bad : xs.length < 2 ^ 4 := fit .here
    rw [size] at bad
    exact (by decide : ¬ (16 < 2 ^ 4)) bad

end ComplexityDocs.Verification.FromMeasurement

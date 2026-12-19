/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Computability.Ram.Compiler.Language.Arena.TotalWalk

/-!
# Reuse a heap representation across reads

Put a proof of `HeapRep placement limit entry.heap target` in the local
context before calling `ram_source_arena_walk`. For a bundled witness,
use `have rep := arena.heapRep`. The walk applies `HeapRep.read_fits` to
the successful lookup from source totality. It checks the source heap and
word width by definitional equality. The view length still needs a bound.

The first read extends the locals and leaves the heap unchanged. The same
representation therefore covers the second read, even at another index.
After a write, supply evidence for the reached heap or prove the loaded
value's range directly.
-/

namespace ComplexityDocs.Verification.ReadEvidence

open Complexity.Language Ram.LanguageCompiler

variable {signatures : List Signature} {program : Program signatures}
    {Γ : List Ty} {entry : State Γ} {w limit depth cursor : Nat}
    {normal : State Γ → Prop} {returned : Value .nat → State Γ → Prop}
    {placement : Nat → Ram.Word w} {target : Ram.Source.State w}

example {xs : Var Γ (.buffer .nat)}
    (total : TotalWP program
      (.read (.var xs) (.nat 0) (.read (.var (.there xs)) (.nat 1) (.ret (.var .here))))
      normal returned entry)
    (len : (entry.locals.get xs).length < 2 ^ w)
    (rep : HeapRep placement limit entry.heap target) :
    ArenaReturns program w limit depth
      (.read (.var xs) (.nat 0) (.read (.var (.there xs)) (.nat 1) (.ret (.var .here))))
      entry cursor cursor (readCodeSize + (readCodeSize + 4)) := by
  ram_source_arena_walk using total as here
  decide

/-!
Even an unused cell must fit. A representation of another heap or one
at a wider word size cannot discharge this obligation. A matching representation alone
does not bound the length of a borrowed view.
-/

example {kind : CellTy} {xs : Atom Γ (.buffer kind)} {i : Atom Γ .nat}
    (total : TotalWP program (.read xs i .skip) normal returned entry)
    (len : (xs.eval entry.locals).length < 2 ^ w)
    {other : Heap} (_unrelated : HeapRep placement limit other target)
    {wide : Nat → Ram.Word (w + 1)} {memory : Ram.Source.State (w + 1)}
    (_wider : HeapRep wide limit entry.heap memory)
    (rep : HeapRep placement limit entry.heap target) :
    ArenaMeasured program w limit depth (result := .nat) (.read xs i .skip)
      (fun _ _ _ steps => steps = readCodeSize) entry cursor := by
  fail_if_success solve | clear rep; ram_source_arena_walk using total as here
  fail_if_success solve | clear len; ram_source_arena_walk using total as here
  ram_source_arena_walk using total as here

end ComplexityDocs.Verification.ReadEvidence

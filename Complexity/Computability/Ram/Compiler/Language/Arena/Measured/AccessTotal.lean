/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Computability.Ram.Compiler.Language.Arena.Measured.Buffer
import Complexity.Language.Heap.Frame
import Complexity.Language.Verification

/-!
# Measuring buffer accesses from source totality

The successful source access bounds the index by the view length. The view
length and cell value still need word bounds. Continuations retain the actual
access equation for later reasoning about contents and aliases.
-/

namespace Ram.LanguageCompiler.ArenaMeasured

open Complexity.Language

variable {signatures : List Signature} {program : Complexity.Language.Program signatures}
variable {w heapLimit depth : Nat} {Γ : List Ty} {result : Ty}
variable {normal : Complexity.Language.State Γ → Prop}
variable {returned : Value result → Complexity.Language.State Γ → Prop}
variable {post : Complexity.Language.State Γ → Control result → Nat → Nat → Prop}
variable {entry : Complexity.Language.State Γ} {cursor : Nat}
variable {kind : CellTy} {buffer : Atom Γ (.buffer kind)} {index : Atom Γ .nat}

/-- Pass the loaded cell, its range and source totality to the scoped body. -/
theorem read_of_total
    {continuation : Complexity.Language.Stmt signatures (kind.toTy :: Γ) result}
    (total : TotalWP program (.read buffer index continuation) normal returned entry)
    (bufferFits : ValueFits w (buffer.eval entry.locals))
    (valueFits : ∀ value,
      entry.heap.read (buffer.eval entry.locals) (index.eval entry.locals) = .ok value →
      ValueFits w (kind.toValue value))
    (body : ∀ value,
      entry.heap.read (buffer.eval entry.locals) (index.eval entry.locals) = .ok value →
      ValueFits w (kind.toValue value) →
      TotalWP program continuation (fun finish => normal finish.tail)
        (fun result finish => returned result finish.tail)
        (Complexity.Language.State.cons (kind.toValue value) entry) →
      ArenaMeasured program w heapLimit depth continuation
        (fun finish control finalCursor steps =>
          post finish.tail control finalCursor (readCodeSize + steps))
        (Complexity.Language.State.cons (kind.toValue value) entry) cursor) :
    ArenaMeasured program w heapLimit depth (.read buffer index continuation) post entry cursor := by
  obtain ⟨value, loaded, rest⟩ := (TotalWP.read_iff _ _ _).mp total
  obtain ⟨_, _, _, bound, _⟩ := Heap.read_eq_ok_iff.mp loaded
  have fits := valueFits value loaded
  exact read loaded bufferFits (Nat.lt_trans bound bufferFits) fits
    (body value loaded fits rest)

variable {value : Atom Γ kind.toTy}

/-- Use the normal source postcondition at the actual updated heap. -/
theorem write_of_total
    (total : TotalWP program (.write buffer index value) normal returned entry)
    (bufferFits : ValueFits w (buffer.eval entry.locals))
    (valueFits : ValueFits w (value.eval entry.locals))
    (outcome : ∀ heap, entry.heap.write (buffer.eval entry.locals) (index.eval entry.locals)
        (kind.ofValue (value.eval entry.locals)) = .ok heap →
      normal ⟨entry.locals, heap⟩ → post ⟨entry.locals, heap⟩ .normal cursor writeCodeSize) :
    ArenaMeasured program w heapLimit depth (.write buffer index value) post entry cursor := by
  obtain ⟨heap, written, result⟩ := (TotalWP.write_iff _ _ _).mp total
  obtain ⟨_, _, _, bound, _⟩ := Heap.write_eq_ok_iff.mp written
  exact write written bufferFits (Nat.lt_trans bound bufferFits) valueFits
    (outcome heap written result)

/-- Resume after a write at the same cursor, charging the normal sequence jump. -/
theorem write_then_of_total {next : Complexity.Language.Stmt signatures Γ result}
    (total : TotalWP program (.seq (.write buffer index value) next) normal returned entry)
    (bufferFits : ValueFits w (buffer.eval entry.locals))
    (valueFits : ValueFits w (value.eval entry.locals))
    (body : ∀ heap, entry.heap.write (buffer.eval entry.locals) (index.eval entry.locals)
        (kind.ofValue (value.eval entry.locals)) = .ok heap →
      TotalWP program next normal returned ⟨entry.locals, heap⟩ →
      ArenaMeasured program w heapLimit depth next
        (fun finish control finalCursor steps =>
          post finish control finalCursor (writeCodeSize + 2 + steps))
        ⟨entry.locals, heap⟩ cursor) :
    ArenaMeasured program w heapLimit depth (.seq (.write buffer index value) next)
      post entry cursor := by
  apply seq
  exact write_of_total ((TotalWP.seq_iff _ _).mp total) bufferFits valueFits body

end Ram.LanguageCompiler.ArenaMeasured

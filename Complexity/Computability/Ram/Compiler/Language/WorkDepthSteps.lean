/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Computability.Ram.Compiler.Language.WorkDepth

/-!
# Paired bounds through deterministic statement prefixes

Each step takes a paired bound at the reached continuation. Tests and heap
operations use evidence at the current entry. These rules bound realized
executions and do not establish word safety or termination.
-/

namespace Ram.LanguageCompiler.StmtWorkDepth

open Complexity.Language

variable {signatures : List Signature} {Γ : List Ty} {result : Ty}
  {program : Complexity.Language.Program signatures} {entry : Complexity.Language.State Γ}
  {work bound : Nat}

/-- A primitive binding extends the locals without consuming a call frame. -/
theorem letPrim {τ : Ty} {value : Prim Γ τ}
    {continuation : Complexity.Language.Stmt signatures (τ :: Γ) result}
    (body : StmtWorkDepth program continuation
      (Complexity.Language.State.cons (value.eval entry.locals) entry) work bound) :
    StmtWorkDepth program (.letPrim value continuation) entry (primCodeSize value + work) bound :=
  ⟨StmtCostBound.letPrim value body.cost, StmtDepthBound.letPrim value body.depth⟩

variable {condition : Atom Γ .bool} {yes no : Complexity.Language.Stmt signatures Γ result}

/-- Charge the true branch and its dispatch when the test is known. -/
theorem ite_true (test : condition.eval entry.locals = true)
    (body : StmtWorkDepth program yes entry work bound) :
    StmtWorkDepth program (.ite condition yes no) entry (work + 3) bound :=
  ⟨StmtCostBound.ite_true test body.cost, StmtDepthBound.ite_true test body.depth⟩

/-- Charge the false branch and its dispatch when the test is known. -/
theorem ite_false (test : condition.eval entry.locals = false)
    (body : StmtWorkDepth program no entry work bound) :
    StmtWorkDepth program (.ite condition yes no) entry (work + 2) bound :=
  ⟨StmtCostBound.ite_false test body.cost, StmtDepthBound.ite_false test body.depth⟩

variable {kind : CellTy} {buffer : Atom Γ (.buffer kind)} {index : Atom Γ .nat}

/-- A successful read determines the local value for both continuation bounds. -/
theorem read {value : CellValue kind}
    {continuation : Complexity.Language.Stmt signatures (kind.toTy :: Γ) result}
    (loaded : entry.heap.read (buffer.eval entry.locals) (index.eval entry.locals) = .ok value)
    (body : StmtWorkDepth program continuation
      (Complexity.Language.State.cons (kind.toValue value) entry) work bound) :
    StmtWorkDepth program (.read buffer index continuation) entry (readCodeSize + work) bound := by
  have tail : ∀ actual,
      entry.heap.read (buffer.eval entry.locals) (index.eval entry.locals) = .ok actual →
      StmtWorkDepth program continuation
        (Complexity.Language.State.cons (kind.toValue actual) entry) work bound := by
    intro actual observed
    obtain rfl := Except.ok.inj (observed.symm.trans loaded)
    exact body
  exact ⟨StmtCostBound.read_of_success (fun v h => (tail v h).cost),
    StmtDepthBound.read_of_success (fun v h => (tail v h).depth)⟩

variable {second : Complexity.Language.Stmt signatures Γ result}

/-- A zero-depth prefix known to finish normally pays only the normal dispatch.
Source determinism identifies the middle state and excludes early return. -/
private theorem seq_normal {first : Complexity.Language.Stmt signatures Γ result}
    {middle : Complexity.Language.State Γ} {charge : Nat}
    (normal : Complexity.Language.Exec program first entry middle .normal)
    (head : StmtWorkDepth program first entry charge 0)
    (body : StmtWorkDepth program second middle work bound) :
    StmtWorkDepth program (.seq first second) entry (charge + 2 + work) bound := by
  constructor
  · intro w depth finish control execution steps cost
    cases cost with
    | @seqNormal _ _ _ _ _ _ reached _ _ firstExec secondExec _ _ firstCost secondCost =>
      obtain rfl := (firstExec.erase.deterministic normal).1
      exact Nat.add_le_add (Nat.add_le_add_right (head.cost firstExec firstCost) 2)
        (body.cost secondExec secondCost)
    | @seqReturn _ _ _ _ _ _ _ _ firstExec _ _ =>
      cases (firstExec.erase.deterministic normal).2
  · exact StmtDepthBound.seq_of_post (post := fun state => state = middle)
      (nextBound := fun _ => bound) head.depth
      (fun h => (h.deterministic normal).1)
      (fun _ h => h.symm ▸ body.depth)
      (fun _ _ => max_le (Nat.zero_le _) (Nat.le_refl _)) (Nat.zero_le _)

/-- An assignment updates its target before the suffix runs. -/
theorem seq_assign {τ : Ty} {target : Var Γ τ} {value : Prim Γ τ}
    (body : StmtWorkDepth program second (entry.set target (value.eval entry.locals)) work bound) :
    StmtWorkDepth program (.seq (.assign target value) second) entry
      (primCodeSize value + 2 + work) bound :=
  seq_normal (.assign target value entry)
    ⟨StmtCostBound.assign target value entry, StmtDepthBound.assign target value entry⟩ body

/-- A successful write passes the actual updated heap and the original locals to the suffix. -/
theorem seq_write {value : Atom Γ kind.toTy} {heap : Heap}
    (written : entry.heap.write (buffer.eval entry.locals) (index.eval entry.locals)
      (kind.ofValue (value.eval entry.locals)) = .ok heap)
    (body : StmtWorkDepth program second ⟨entry.locals, heap⟩ work bound) :
    StmtWorkDepth program (.seq (.write buffer index value) second) entry
      (writeCodeSize + 2 + work) bound :=
  seq_normal (.write written)
    ⟨StmtCostBound.write buffer index value entry, StmtDepthBound.write buffer index value entry⟩ body

end Ram.LanguageCompiler.StmtWorkDepth

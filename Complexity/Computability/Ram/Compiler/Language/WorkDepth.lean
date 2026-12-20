import Complexity.Computability.Ram.Compiler.Language.CostBound
import Complexity.Computability.Ram.Compiler.Language.DepthBound

/-!
# Joint work and internal call depth bounds

The two projections share one source entry or function precondition. Work bounds
the instruction count of any realized execution. Depth suffices to realize the
same outcome at the same word width. Both claims are conditional on execution.
-/

namespace Ram.LanguageCompiler

open Complexity.Language

/-- Instruction and nesting bounds at one statement entry. -/
structure StmtWorkDepth {signatures : List Signature} {Γ : List Ty} {result : Ty}
    (program : Complexity.Language.Program signatures)
    (stmt : Complexity.Language.Stmt signatures Γ result)
    (entry : Complexity.Language.State Γ) (work bound : Nat) : Prop where
  cost : StmtCostBound program stmt entry work
  depth : StmtDepthBound program stmt entry bound

/-- Instruction and internal nesting bounds for returning calls on a common domain. -/
structure FunctionWorkDepth {signatures : List Signature}
    (program : Complexity.Language.Program signatures)
    (fn : Fin signatures.length) (pre : Env (signatures.get fn).params → Heap → Prop)
    (work bound : Env (signatures.get fn).params → Heap → Nat) : Prop where
  cost : FunctionCostBound program fn pre work
  depth : FunctionDepthBound program fn pre bound

variable {signatures : List Signature} {program : Complexity.Language.Program signatures}

/-- Enlarge the two prices independently after proving both at the same entry. -/
theorem StmtWorkDepth.mono {Γ : List Ty} {result : Ty}
    {stmt : Complexity.Language.Stmt signatures Γ result}
    {entry : Complexity.Language.State Γ} {work bound work' bound' : Nat}
    (h : StmtWorkDepth program stmt entry work bound)
    (budget : work ≤ work') (capacity : bound ≤ bound') :
    StmtWorkDepth program stmt entry work' bound' :=
  ⟨StmtCostBound.mono h.cost budget, StmtDepthBound.mono h.depth capacity⟩

namespace FunctionWorkDepth

variable {fn : Fin signatures.length} {pre : Env signatures[fn].params → Heap → Prop}
variable {work bound work' bound' : Env signatures[fn].params → Heap → Nat}

/-- Return-flag initialization adds two instructions and no internal call frame. -/
theorem of_stmt (body : ∀ args heap, pre args heap →
    StmtWorkDepth program (program.body fn) ⟨args, heap⟩ (work args heap) (bound args heap)) :
    FunctionWorkDepth program fn pre (fun args heap => work args heap + 2) bound :=
  ⟨FunctionCostBound.of_stmt (fun args heap h => (body args heap h).cost),
    FunctionDepthBound.of_stmt (fun args heap h => (body args heap h).depth)⟩

/-- Compare both function bounds pointwise on the original domain. -/
theorem mono_bound (h : FunctionWorkDepth program fn pre work bound)
    (budget : ∀ args heap, pre args heap → work args heap ≤ work' args heap)
    (capacity : ∀ args heap, pre args heap → bound args heap ≤ bound' args heap) :
    FunctionWorkDepth program fn pre work' bound' :=
  ⟨FunctionCostBound.mono_bound h.cost budget, FunctionDepthBound.mono_bound h.depth capacity⟩

end FunctionWorkDepth

end Ram.LanguageCompiler

/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Computability.Ram.Compiler.Language.WorkDepth

/-!
# Work and internal depth across calls with postconditions

Both bounds use one program and one resource domain. The continuation
can use the returned value and actual heap even when the caller discards
the result. Sequential calls reuse capacity after returning.
-/

namespace Ram.LanguageCompiler

open Complexity.Language

variable {signatures : List Signature} {Γ : List Ty} {result : Ty}
    {program : Complexity.Language.Program signatures} {entry : Complexity.Language.State Γ}
    {fn : Fin signatures.length} {args : Args Γ signatures[fn].params}
    {resourcePre pre : Env signatures[fn].params → Heap → Prop}
    {post : Env signatures[fn].params → Heap → Value signatures[fn].result → Heap → Prop}
    {calleeBound : Env signatures[fn].params → Heap → Nat} {nextBound : Nat}

/-- After a discarded result, resume with the caller's locals and the callee's
final heap. The returned value still witnesses the postcondition. -/
theorem StmtDepthBound.call_seq_uniform
    {second : Complexity.Language.Stmt signatures Γ result}
    (callee : FunctionDepthBound program fn resourcePre calleeBound)
    (specification : FunctionTotal program fn pre post)
    (resourceInput : resourcePre (args.eval entry.locals) entry.heap)
    (input : pre (args.eval entry.locals) entry.heap)
    (body : ∀ value heap, post (args.eval entry.locals) entry.heap value heap →
      StmtDepthBound program second ⟨entry.locals, heap⟩ nextBound) :
    StmtDepthBound program (.seq (.call fn args .skip) second) entry
      (max (calleeBound (args.eval entry.locals) entry.heap + 1) nextBound) := by
  refine StmtDepthBound.seq_of_post
    (firstBound := calleeBound (args.eval entry.locals) entry.heap + 1)
    (nextBound := fun _ => nextBound)
    (post := fun middle => ∃ value heap, middle = ⟨entry.locals, heap⟩ ∧
      post (args.eval entry.locals) entry.heap value heap)
    ?_ ?_ ?_ (fun _ _ => Nat.le_refl _) (Nat.le_max_left _ _)
  · refine StmtDepthBound.mono (StmtDepthBound.call_of_spec (args := args) (entry := entry) (result := result)
        (continuation := .skip) (nextBound := 0) callee specification resourceInput input
        (fun _ _ _ => StmtDepthBound.skip _)) ?_
    exact max_le (Nat.le_refl _) (Nat.zero_le _)
  · intro middle execution
    cases execution with
    | callReturn returned skipped =>
      cases skipped
      exact ⟨_, _, rfl, specification.postcondition input returned⟩
  · rintro middle ⟨value, heap, rfl, property⟩
    exact body value heap property

variable {calleeWork : Env signatures[fn].params → Heap → Nat} {nextWork : Nat}

/-- Charge the call and normal sequence dispatch, reusing depth for the next statement. -/
theorem StmtWorkDepth.call_seq_uniform
    {second : Complexity.Language.Stmt signatures Γ result}
    (callee : FunctionWorkDepth program fn resourcePre calleeWork calleeBound)
    (specification : FunctionTotal program fn pre post)
    (resourceInput : resourcePre (args.eval entry.locals) entry.heap)
    (input : pre (args.eval entry.locals) entry.heap)
    (body : ∀ value heap, post (args.eval entry.locals) entry.heap value heap →
      StmtWorkDepth program second ⟨entry.locals, heap⟩ nextWork nextBound) :
    StmtWorkDepth program (.seq (.call fn args .skip) second) entry
      (callCost program fn (calleeWork (args.eval entry.locals) entry.heap) + 2 + nextWork)
      (max (calleeBound (args.eval entry.locals) entry.heap + 1) nextBound) :=
  ⟨StmtCostBound.call_seq_uniform callee.cost specification resourceInput input
      (fun value heap h => (body value heap h).cost),
    StmtDepthBound.call_seq_uniform callee.depth specification resourceInput input
      (fun value heap h => (body value heap h).depth)⟩

/-- Bind the actual result and use its postcondition for both continuation bounds. -/
theorem StmtWorkDepth.call_of_spec
    {continuation : Complexity.Language.Stmt signatures (signatures[fn].result :: Γ) result}
    (callee : FunctionWorkDepth program fn resourcePre calleeWork calleeBound)
    (specification : FunctionTotal program fn pre post)
    (resourceInput : resourcePre (args.eval entry.locals) entry.heap)
    (input : pre (args.eval entry.locals) entry.heap)
    (body : ∀ value heap, post (args.eval entry.locals) entry.heap value heap →
      StmtWorkDepth program continuation
        (Complexity.Language.State.cons value ⟨entry.locals, heap⟩) nextWork nextBound) :
    StmtWorkDepth program (.call fn args continuation) entry
      (callCost program fn (calleeWork (args.eval entry.locals) entry.heap) + nextWork)
      (max (calleeBound (args.eval entry.locals) entry.heap + 1) nextBound) :=
  ⟨StmtCostBound.call_of_spec callee.cost specification resourceInput input
      (fun value heap h => (body value heap h).cost),
    StmtDepthBound.call_of_spec callee.depth specification resourceInput input
      (fun value heap h => (body value heap h).depth)⟩

end Ram.LanguageCompiler

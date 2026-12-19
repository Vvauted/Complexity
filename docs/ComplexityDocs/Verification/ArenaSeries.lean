/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Computability.Ram.Compiler.Language.Arena.Series.Amortized
import Complexity.Computability.Ram.Compiler.Language.Arena.Series.Space

/-!
# From one preloaded arena call to a batch

[Sessions](ComplexityDocs/Verification/Sessions.html) ·
[Fixed placement](ComplexityDocs/Verification/CallSeries.html)

Use `ArenaSeries` when successive calls may return new placements or cursors.
The plan selects typed arguments and expected replies mathematically. Each
entry assumes preloaded inputs. Loading, argument preparation, the driver
and I/O are outside the bound. Use `Session` for a protocol that must pass
state words from a previous RAM result.

Prove source correctness and termination independently of any budget.
For the resource proof, choose an invariant relating the model to the
current memory. For example, a buffer update needs a valid view and an
in-range index. Show that the returned heap represents the new contents
and preserves observations needed later, including any disjoint views.
Prove width and capacity for the launch at the current cursor.

The theorem below is conditional on that local work. Supply a launch,
its execution, the typed reply equality and the local estimates for each
allowed request. `Legal` checks the next request against the updated model.
The invariant must hold at `ofExecution`, including the returned placement
and private memory. No premise asks for a run of the remaining requests.
-/

namespace ComplexityDocs.Verification.ArenaSeries

open Complexity.Language Ram Ram.LanguageCompiler

variable {signatures : List Signature} {program : Complexity.Language.Program signatures}
    {Model Request : Type} (plan : Ram.LanguageCompiler.ArenaSeries program Model Request)
    {w limit : Nat}

/-- Keep the exact source heaps, time and seeded footprint of one run. -/
theorem batch {inv : Model → Session.State w limit → Prop}
    {allowed : Model → Request → Prop} {cap : Nat}
    (potential : Model → Nat) (charge : Model → Request → Nat)
    (step : ∀ m r (s : Session.State w limit), inv m s → allowed m r →
      ∃ depth, FunctionArenaLaunch program (plan.slot r) depth limit s.placement
          (plan.args m r) s.heap s.cursor s.entry ∧
        ∃ out : FunctionArenaExecution program (plan.slot r) depth limit s.placement
            (plan.args m r) s.heap s.entry,
          out.value = plan.expected m r ∧
          inv (plan.next m r) (Session.State.ofExecution out) ∧
          out.result.steps + potential (plan.next m r) ≤ potential m + charge m r ∧
          depth + 1 ≤ cap)
    {m : Model} {current : Session.State w limit} {rs : List Request}
    (initial : inv m current) (legal : plan.Legal allowed m rs)
    {seed : Finset (Word w)} {extent : Nat}
    (below : ∀ address ∈ seed, address.toNat < extent) :
    ∃ final steps accesses frames,
      plan.Run m current rs final steps accesses frames ∧
      inv (plan.finish m rs) final ∧
      plan.Eval m current.heap rs final.heap ∧
      steps + potential (plan.finish m rs) ≤ potential m + plan.charges charge m rs ∧
      frames ≤ cap ∧
      (seed ∪ accesses).card ≤
        max extent (limit + frames * ABI.frameSize (programControl program)) := by
  obtain ⟨final, steps, accesses, frames, run, done, time, peak⟩ :=
    plan.run_amortized (cap := cap) potential charge (by
      intro model request state valid ok
      obtain ⟨depth, launch, out, reply, preserved, cost, fits⟩ :=
        step model request state valid ok
      exact ⟨⟨depth, launch, out, reply⟩, preserved, cost, fits⟩) initial legal
  exact ⟨final, steps, accesses, frames, run, done, run.source, time, peak,
    run.seeded_card_le_max below⟩

/-!
`run.source` retains the exact initial and final heaps. The charges follow
the same model updates. For ordinary charges use `run_bound`. The peak
counts admitted frames (maximum depth allowance plus the entry frame,
zero for an empty batch). It gives an upper bound on stack space, without
measuring live storage. The access union counts reused addresses once.

Choose a seed covering the preloaded words you want to count. With only
its cardinality, use `run.seeded_card_le seed` to add that count once.
The maximum above needs an exclusive address bound. A seed containing
just word 7 has size one but needs extent at least eight.
-/

/-- Cardinality cannot replace the address premise of `seeded_card_le_max`. -/
theorem sparseSeed :
    let seed : Finset (Word 4) := {7}
    seed.card = 1 ∧ ¬ (∀ address ∈ seed, address.toNat < seed.card) := by
  refine ⟨by simp, fun below => ?_⟩
  have impossible := below 7 (by simp)
  simp at impossible

end ComplexityDocs.Verification.ArenaSeries

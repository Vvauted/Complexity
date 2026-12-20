/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Computability.Ram.Compiler.Language.Arena.Measured.CallWitness
import Complexity.Computability.Ram.Compiler.Language.Arena.Measured.Resume
import Complexity.Language.Syntax

/-!
# Using a measured call's observations

[Returning blocks](ComplexityDocs/Verification/ReturnStep.html) ·
[Allocating calls](ComplexityDocs/Verification/ReturnCall.html)

The first read supplies the index for the second. The buffers may alias.
The second read is justified at the entry heap, so we need evidence that
it still succeeds at the heap reached by the first call.

After `arena_invoke`, discharge any remaining input, range and depth
goals. On the quantified continuation, use `arena_resume` to introduce
the result, reached heap, postcondition and result range. It projects
conjuncts, substitutes direct equations for the result or heap, then
runs `arena_return_step` up to the next effect.

Use `arena_resume as key middle post keyFits` when you need names.
In the first proof, both `key` and `middle` disappear by substitution.
The next call can use `keyFits` as a range proof for `i`. The second
read still requires its own evidence.
-/

namespace ComplexityDocs.Verification.CallObservations

open Complexity.Language Ram.LanguageCompiler

source_program Lookup where
  def fetch (xs : Buffer Nat) (i : Nat) : Nat := do
    let x ← xs.get i
    return x

  def indirect (keys : Buffer Nat) (data : Buffer Nat) : Nat := do
    let i ← fetch keys 0
    let x ← fetch data i
    return x

private theorem fetch_total (x : Nat) (post : Heap → Nat → Heap → Prop)
    (establish : ∀ h, post h x h) :
    FunctionTotal Lookup.program Lookup.fetchId
      (fun args h => h.read args.head args.tail.head = .ok x)
      (fun _ => post) := by
  ram_source_total_intro (xs i)
  intro h loaded
  refine TotalWP.read loaded ?_
  exact (TotalWP.ret_iff _).mpr (establish h)

private theorem observed (x : Nat) :
    FunctionTotal Lookup.program Lookup.fetchId
      (fun args h => h.read args.head args.tail.head = .ok x)
      (fun _ h y finish => y = x ∧ finish = h) :=
  fetch_total x _ (fun _ => ⟨rfl, rfl⟩)

variable {w limit cursor available i x : Nat} {h : Heap} {keys data : Buffer .nat}

private theorem measured {xs : Buffer .nat} (loaded : h.read xs i = .ok x)
    (len : xs.length < 2 ^ w) (index : i < 2 ^ w) (small : x < 2 ^ w) :
    ArenaReturns Lookup.program w limit 0 Lookup.fetchBody ⟨Lookup.fetch_args xs i, h⟩
      cursor cursor (readCodeSize + 4) := by
  refine ArenaMeasured.read loaded len index small ?_
  exact ArenaMeasured.ret small ⟨_, rfl, rfl, le_rfl⟩

/-!
Each sibling pays for initialization inside its own call. The final four
steps return the scalar. Both calls can reuse the same stack slot.
To see the depth goal, keep the caller's inequality behind a function
until the first invocation. Removing initialization from that call would
change the requested price. This checks the formula, not a lower bound.
-/

private def charge : Nat :=
  callCost Lookup.program Lookup.fetchId (readCodeSize + 4 + 2)

variable (first : h.read keys 0 = .ok i) (second : h.read data i = .ok x)
    (kl : keys.length < 2 ^ w) (dl : data.length < 2 ^ w)
    (index : i < 2 ^ w) (small : x < 2 ^ w) (room : 1 ≤ available)

include first second kl dl index small room in
private theorem direct :
    ArenaReturns Lookup.program w limit available Lookup.indirectBody
      ⟨Lookup.indirect_args keys data, h⟩ cursor cursor (charge + (charge + 4)) := by
  fail_if_success
    change ArenaReturns Lookup.program w limit available Lookup.indirectBody
      ⟨Lookup.indirect_args keys data, h⟩ cursor cursor
      (callCost Lookup.program Lookup.fetchId (readCodeSize + 4) + (charge + 4))
  have depth : Unit → 1 ≤ available := fun _ => room
  clear room
  arena_return_step
  arena_invoke using (measured first kl (Nat.two_pow_pos w) index), (observed i)
  · change 1 ≤ available
    fail_if_success arena_resume
    fail_if_success solve | clear depth; omega
    exact depth ()
  have room := depth ()
  arena_resume as key middle post keyFits
  have loaded : h.read data i = .ok x := by
    fail_if_success solve | clear second; assumption
    exact second
  have safe : i < 2 ^ w := by
    fail_if_success solve | clear index keyFits; omega
    exact keyFits
  arena_invoke using (measured loaded dl safe small), (observed x)
  arena_resume

/-!
## Select one read per call

Use `given` to supply the successful read to `measured`. The actual call
fixes the buffer, index and heap. The read fixes the payload before the
remaining word ranges are checked. Here `observed i` and `observed x` are
already specialized source contracts.

Both read proofs are in scope throughout. Swapping them must fail even
when the correct proof is available. Clearing `index` after resumption
makes the second call rely on the returned range. Even with the correct
read, the invocation must reject a missing payload bound (`small`) or
buffer length bound (`dl`). The caller still needs one available frame
and pays for both calls.
-/

include first second kl dl index small room in
private theorem indirectFromReads :
    ArenaReturns Lookup.program w limit available Lookup.indirectBody
      ⟨Lookup.indirect_args keys data, h⟩ cursor cursor (charge + (charge + 4)) := by
  arena_return_step
  fail_if_success arena_invoke using measured, (observed i) given second
  arena_invoke using measured, (observed i) given first
  arena_resume as key middle post keyFits
  clear index
  fail_if_success arena_invoke using measured, (observed x) given first
  fail_if_success (clear small; arena_invoke using measured, (observed x) given second)
  fail_if_success (clear dl; arena_invoke using measured, (observed x) given second)
  fail_if_success solve
    | clear room
      arena_invoke using measured, (observed x) given second
      arena_resume
  arena_invoke using measured, (observed x) given second
  arena_resume

/-!
## A weaker observation

Here the first call publishes an abstract result predicate and a conditional
heap equation. Use the supplied elimination rule and discharge the condition
before reusing the read. The range proof alone cannot identify the index.
Here `key` and `middle` survive. Split the retained `post` to name its
two components. The second call can use `second` once the supplied
proofs identify the key and establish preservation. For a mutating
callee, supply a read at the reached heap or transport it with a frame.
-/

include first second kl dl index small room in
private theorem guarded (P : Nat → Prop) (publish : P i) (identify : ∀ y, P y → y = i)
    (G : Prop) (allow : G) :
    ArenaReturns Lookup.program w limit available Lookup.indirectBody
      ⟨Lookup.indirect_args keys data, h⟩ cursor cursor (charge + (charge + 4)) := by
  arena_return_step
  arena_invoke using (measured first kl (Nat.two_pow_pos w) index),
    (fetch_total i (fun start y finish => P y ∧ (G → finish = start))
      (fun _ => ⟨publish, fun _ => rfl⟩))
  arena_resume as key middle post keyFits
  obtain ⟨seen, preserve⟩ := post
  have same : key = i := by
    fail_if_success solve | clear identify; omega
    exact identify key seen
  subst key
  have unchanged : middle = h := by
    fail_if_success assumption
    fail_if_success solve | clear allow; apply preserve; assumption
    exact preserve allow
  subst middle
  arena_invoke using (measured second dl keyFits small), (observed x)
  arena_resume

end ComplexityDocs.Verification.CallObservations

# R32 composition client

## Freeze before checking

The composition author owns this client and its measurements. The coordinator
owns the driver. Reference allocation in percent is 25 heap, 25 shared facts,
20 calls, 15 control, 10 bounds, 5 diagnostics. This client concentrates on
the first three together because a later call needs an earlier updated snapshot.

On independently sized disjoint A and B, apply boundedMap to A with cap p,
then to B with cap q, then to A with cap q. Return B. Write M(c,x) for
mapping min(n+1,c) over x. Require B = M(q,b) and A = M(q,M(p,a))
at the returned heap, with no machine premises in the source theorem.
The views can share a backing object. For example a = #[0], b = #[1,4],
p = 2, q = 3 gives successive changes to #[1], #[2,3], #[2].

Measure the generated body on those arguments and heap at arbitrary arena
limit and unchanged cursor, depth two. Require positive width, fitting
lengths and caps and fitting increments on a, b, M(p,a). Each call pays
the imported callCost on boundedMapBodyBound of its actual snapshot size
plus two for sequencing. Finish with the buffer return charge. Compare
manual transport and arena_invoke_fixed contract with arena_resume and
heap_frame on the same statement. Keep source proof and leaf mapContract
fixed. Check missing separation on the transport and missing increment
safety independently. No downstream cases used.

## Baseline and first replay

The read-only file R32baseline.lean in the assigned WSL scratch contains
the complete checked manual and framed proofs before the driver cache sync.
The first compilation rejected grouped source parameters and an invalid
price conversion path. Separate binders and a rewrite of the second
occurrence of a.size by Array.size_map repaired these issues.

* adjust_eval uses three boundedMap_eval_frame applications, three explicit
  frame transports (including one reversed separation and the final return
  observation), then one generated equation and bind simplification.
* manual uses three mapContract invocations with the same embedding,
  three introductions of four continuation fields, two transports
  (post₁.2 with right, post₂.2 with post₁.1), one reversed separation
  and arena_return_step. The named intermediate facts are available to
  all three contract domains. No transport for the return is needed by
  ArenaReturns itself.
* First old automation attempt used bare arena_resume and all_goals try
  heap_frame after calls two and three. At the second resume Lean reported
  introN on tail.allowed.left, ys.Contents callHeap b. The checked framed
  baseline names the first two observations and uses heap_frame using
  [post₁] then [post₁, post₂]. Thus two search commands with three bundle
  mentions already remove both explicit transports and the symmetry step.
  The three invocations and three resumes remain.
* After syncing driver32a the exact first replacement was

```lean
theorem replay :
    ArenaReturns program w limit 2 adjustBody ⟨adjust_args xs ys p q, heap⟩
      cursor cursor (price a.size b.size) := by
  unfold price
  have same : (updated p a).size = a.size := Array.size_map
  nth_rw 2 [← same]
  unfold passPrice
  arena_call contract (mapContract positive a incA) via imports.Implementation.embedding as v₁ h₁ post₁ fits₁
  arena_call contract (mapContract positive b incB) via imports.Implementation.embedding as v₂ h₂ post₂ fits₂
  arena_call contract (mapContract positive (updated p a) again)
    via imports.Implementation.embedding
```

The third command failed at line 110 with “arena_invoke_fixed expects a
measured return”. A later invocation cannot consume a pending input.
The old bare-search failure makes visibility of the conjunction worth
checking in the resume pass. This is a diagnosis to investigate.

## Checked workaround and review

Keep the named returns. Immediately after calls one and two use
`obtain ⟨x₁, f₁⟩ := post₁` and `obtain ⟨y₂, f₂⟩ := post₂`.
Now all three arena_call steps succeed. This is five call-related commands
against eight in framed, counting each multiline invocation once. Both
require two explicit interventions for frame visibility. The driver saves
separate resumes and the repeated reference to post₁ in the second search.
There is no demonstrated gain in frame reasoning. No private helper,
registration, new leaf or hidden transport was added. The two public
pricing definitions and updated are shared by the proofs. All versions
supply the three snapshots, increment proofs, embedding at every call,
depth, cap and length ranges, initial observations and separation. They
share the four price setup commands including one size rewrite.

The separation control initially inherited another separation from outer
section variables, so clearing the local one still succeeded. Scoping all
measurement variables inside their section removed that confound. Now
heap_frame fails with separation cleared and succeeds with it present.
The two-bit control needed simp on updated and the dependent index in
place of decide. It proves the original increment condition and refutes
the next one for #[2] capped at 3.

Direct WSL Lean checks under the shared lock passed for the full file and
a separate Audit32.lean. Each of adjust_eval, manual, framed and replay
reported only propext, Classical.choice and Quot.sound. The cost is a body
upper bound on this generated program with unchanged cursor. There is no
launch or physical-space theorem. The source proof still handles the
final frame independently. Next check whether exposing the conjunction
at resume removes both obtain steps, then test a contract whose post is
conditional to ensure its frame stays conditional.

## Driver A diagnostic and preserved proofs

A scratch trace_state immediately after each of the first two calls
without obtain showed zero projected callFact hypotheses. In the resumed
continuations both postconditions had raw and headBeta head
`Implementation.boundedMap_onArgs`. A generic probe on the actual local
types found `And` with both reducible and default whnf. The first call
left only ArenaReturns. The second left tail.allowed.left, tail.input and
tail.paid before tail.tail. All three were `ys.Contents h₁ b`, headed by
Buffer.Contents without metavariables. Their normalized context already
showed post₁ as And, but heap_frame lacked a standalone PreservesOutside
hypothesis. The third invocation encountered the first pending input.

The original manual and framed proofs are reproduced below with the
checked A workaround and controls. The failed direct A replacement is
recorded above.

```lean
import Complexity.Computability.Ram.Compiler.Language.Arena.Measured.FramedCall
import Examples.Language.MapContract
import Complexity.Language.Heap.Automation
import Complexity.Computability.Ram.Compiler.Language.Arena.Measured.Resume

/-!
# Alternating updates to two disjoint views

The third call consumes the first result across a write to the second view.
The returned view must still contain the second result after the third call.
-/

namespace Complexity.Language.Examples.Traversal

open Ram.LanguageCompiler

source_program Alternating importing Implementation where
  def adjust (xs : Buffer Nat) (ys : Buffer Nat) (p : Nat) (q : Nat) : Buffer Nat := do
    Implementation.boundedMap xs p
    Implementation.boundedMap ys q
    Implementation.boundedMap xs q
    return ys

namespace Alternating

/-- Contents after one pass. -/
def updated (cap : Nat) (a : Array Nat) := a.map fun n => min (n + 1) cap

variable {xs ys : Buffer .nat} {a b : Array Nat} {heap : Heap}

/-- Both observations hold together on the heap of the returned view. -/
theorem adjust_eval (p q : Nat) (left : xs.Contents heap a) (right : ys.Contents heap b)
    (sep : xs.Disjoint ys) :
    ∃ finish, adjust xs ys p q heap = Part.some (.ok ys, finish) ∧
      xs.Contents finish (updated q (updated p a)) ∧ ys.Contents finish (updated q b) := by
  obtain ⟨h₁, first, x₁, f₁⟩ := boundedMap_eval_frame xs p left
  obtain ⟨h₂, second, y₂, f₂⟩ := boundedMap_eval_frame ys q (f₁.contents sep right)
  obtain ⟨h₃, third, x₃, f₃⟩ := boundedMap_eval_frame xs q (f₂.contents sep.symm x₁)
  refine ⟨h₃, ?_, x₃, f₃.contents sep y₂⟩
  rw [adjust_eq]
  simp only [ExceptT.bind, ExceptT.bindCont, ExceptT.pure, ExceptT.mk,
    Bind.bind, Pure.pure, StateT.bind, StateT.pure, first, second, third, Part.bind_some]

/-- One imported traversal including normal sequencing. -/
def passPrice (n : Nat) : Nat :=
  callCost program (imports.Implementation.map.toFun Implementation.boundedMapId)
    (boundedMapBodyBound n) + 2

/-- Bound for the body with both passes over the first view charged. -/
def price (m n : Nat) : Nat :=
  passPrice m + (passPrice n + (passPrice m + (2 * fieldCount (.buffer .nat) + 2)))

section

variable {p q w : Nat} (limit cursor : Nat) (positive : 0 < w)
    (left : xs.Contents heap a) (right : ys.Contents heap b) (sep : xs.Disjoint ys)
    (xl : xs.length < 2 ^ w) (yl : ys.length < 2 ^ w) (hp : p < 2 ^ w) (hq : q < 2 ^ w)
    (incA : ∀ i (h : i < a.size), a[i] + 1 < 2 ^ w)
    (incB : ∀ i (h : i < b.size), b[i] + 1 < 2 ^ w)
    (again : ∀ i (h : i < (updated p a).size), (updated p a)[i] + 1 < 2 ^ w)

include positive left right sep xl yl hp hq incA incB again

/-- Explicit transport through each intervening call. -/
theorem manual :
    ArenaReturns program w limit 2 adjustBody ⟨adjust_args xs ys p q, heap⟩
      cursor cursor (price a.size b.size) := by
  unfold price
  have same : (updated p a).size = a.size := Array.size_map
  nth_rw 2 [← same]
  unfold passPrice
  arena_invoke_fixed contract (mapContract positive a incA) via imports.Implementation.embedding
  intro v₁ h₁ post₁ fits₁
  have y₁ : ys.Contents h₁ b := Buffer.PreservesOutside.contents post₁.2 sep right
  arena_invoke_fixed contract (mapContract positive b incB) via imports.Implementation.embedding
  intro v₂ h₂ post₂ fits₂
  have x₂ : xs.Contents h₂ (updated p a) :=
    Buffer.PreservesOutside.contents post₂.2 sep.symm post₁.1
  arena_invoke_fixed contract (mapContract positive (updated p a) again)
    via imports.Implementation.embedding
  intro v₃ h₃ post₃ fits₃
  arena_return_step

/-- Frame search discharges the three input predicates of each later call. -/
theorem framed :
    ArenaReturns program w limit 2 adjustBody ⟨adjust_args xs ys p q, heap⟩
      cursor cursor (price a.size b.size) := by
  unfold price
  have same : (updated p a).size = a.size := Array.size_map
  nth_rw 2 [← same]
  unfold passPrice
  arena_invoke_fixed contract (mapContract positive a incA) via imports.Implementation.embedding
  arena_resume as v₁ h₁ post₁ fits₁
  arena_invoke_fixed contract (mapContract positive b incB) via imports.Implementation.embedding
  all_goals try heap_frame using [post₁]
  arena_resume as v₂ h₂ post₂ fits₂
  arena_invoke_fixed contract (mapContract positive (updated p a) again)
    via imports.Implementation.embedding
  all_goals try heap_frame using [post₁, post₂]
  arena_resume

/-- The same price with automatic invocation and resumption. -/
theorem replay :
    ArenaReturns program w limit 2 adjustBody ⟨adjust_args xs ys p q, heap⟩
      cursor cursor (price a.size b.size) := by
  unfold price
  have same : (updated p a).size = a.size := Array.size_map
  nth_rw 2 [← same]
  unfold passPrice
  arena_call contract (mapContract positive a incA)
    via imports.Implementation.embedding as v₁ h₁ post₁ fits₁
  obtain ⟨x₁, f₁⟩ := post₁
  arena_call contract (mapContract positive b incB)
    via imports.Implementation.embedding as v₂ h₂ post₂ fits₂
  obtain ⟨y₂, f₂⟩ := post₂
  arena_call contract (mapContract positive (updated p a) again)

    via imports.Implementation.embedding

end

-- A frame alone cannot transport another view without separation.
example {finish : Heap} (frame : xs.PreservesOutside heap finish)
    (right : ys.Contents heap b) (sep : xs.Disjoint ys) : ys.Contents finish b := by
  fail_if_success (clear sep; heap_frame)
  heap_frame

-- The first increment fits two bits, but the next one overflows before clipping.
example : (∀ i (h : i < (#[2] : Array Nat).size), (#[2] : Array Nat)[i] + 1 < 2 ^ 2) ∧
    ¬ (∀ i (h : i < (updated 3 #[2]).size), (updated 3 #[2])[i] + 1 < 2 ^ 2) := by
  constructor
  · intro i h
    have : i = 0 := by simp at h; omega
    subst i
    simp
  · intro fits
    have bad := fits 0 (by simp [updated])
    simp [updated] at bad

end Alternating
end Complexity.Language.Examples.Traversal
```

## Driver B replay

After syncing the frozen driver32b cache, the exact failed direct A
replacement above passed on the first attempt, including both named
returns. Removing both unused as clauses also passed. No client projection,
substitution, hint, new helper or change to a claim was necessary.

| Measured proof | Call-related commands | Explicit frame work |
| --- | ---: | --- |
| manual | 9 | Two transports, including one reversed separation |
| framed | 8 | Two searches with three post bundle mentions |
| A workaround | 5 | Two obtain commands |
| B replay | 3 | None |

Each row excludes the same four price setup commands. Manual counts
three invocations, three introductions, two have commands and the return.
B exposes the conjunction early enough to reuse existing frame search.
The snapshots, increment proofs, embedding, separation, word premises
and size rewrite remain supplied. The source theorem still proves all
three transports. Both controls passed unchanged. A separate locked
WSL Lean audit reported exactly propext, Classical.choice and Quot.sound
for each of adjust_eval, manual, framed and replay on the final file.

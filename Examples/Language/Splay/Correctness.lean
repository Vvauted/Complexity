/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Examples.Language.Splay.CorrectnessLeft
import Examples.Language.Splay.CorrectnessRight
import Complexity.Language.Verification.CallEvidence
import Complexity.Language.Verification.CertifiedBranch
import Complexity.Tactic.BranchSteps
import Examples.Language.Splay.Descent
import Examples.Language.Splay.Specification

/-!
# Correctness and successful termination of the in-place splay access

One induction on the original mathematical tree verifies the actual recursive
source program. The representation supplies all successful buffer accesses;
shared subtree frames reconnect each recursive result without extra stores.
No proposed running-time bound or backend capacity is needed for this proof.

The output keeps its exact inorder node sequence, hence also uniqueness and BST
order, and its root is the matching or last-visited node of ordinary search.
The rotation certificate refers to that same execution and is available for
the separate compiler-cost and amortized proofs.
-/

namespace Complexity.Language.Examples.Splay

open BufferTree
open scoped Std.Do Part.TotalCorrectness

/-- The source claim for all legal entries of one mathematical tree. -/
def SplayTotal (key : Nat → Nat) (query : Nat) (tree : Tree Nat) : Prop :=
  Implementation.splay_contract
    (fun keys left right currentRoot currentQuery heap =>
      currentRoot = root tree ∧ currentQuery = query ∧ Input key keys left right tree heap)
    (fun keys left right _ _ => Post key keys left right query tree)

/-- Recover the actual recursive result on its own entry heap, including the
frame needed to reconnect this subtree. -/
theorem SplayTotal.access {key : Nat → Nat} {query : Nat} {tree : Tree Nat}
    (source : SplayTotal key query tree) {keys left right : Buffer .nat} {heap : Heap}
    (input : Input key keys left right tree heap) :
    AccessResult key keys left right query tree heap := by
  obtain ⟨v, finish, call, final, eq, rep, trace, frame⟩ :=
    FunctionTotal.evidence source
      (Implementation.splay_args keys left right (root tree) query) heap ⟨rfl, rfl, input⟩
  subst v
  exact ⟨final, finish, call.success, rep, trace, frame⟩

private theorem certify {key : Nat → Nat} {query : Nat} {tree : Tree Nat}
    (prove : ∀ (keys left right : Buffer .nat) (heap : Heap),
      Input key keys left right tree heap → AccessResult key keys left right query tree heap) :
    SplayTotal key query tree := by
  apply (Implementation.splay_total_iff _ _).mpr
  rintro keys left right _ _ heap ⟨rfl, rfl, input⟩
  obtain ⟨final, finish, executed, finalRep, trace, preserved⟩ := prove keys left right heap input
  exact ⟨root final, finish, executed, final, rfl, finalRep, trace, preserved⟩

section

variable {key : Nat → Nat} {keys left right : Buffer .nat} {heap : Heap}
  {id : Nat} {a b : Tree Nat}

private theorem Input.leftChild (h : Input key keys left right (.node id a b) heap) :
    Input key keys left right a heap :=
  ⟨(Rep.node_iff.mp h.represented).2.2.2.2.1, Tree.nodup_inorder_left h.unique,
    h.keysLeft, h.keysRight, h.leftRight⟩

private theorem Input.rightChild (h : Input key keys left right (.node id a b) heap) :
    Input key keys left right b heap :=
  ⟨(Rep.node_iff.mp h.represented).2.2.2.2.2, Tree.nodup_inorder_right h.unique,
    h.keysLeft, h.keysRight, h.leftRight⟩

end

/-- Prove the source contract during the descent. Each observer receives
that contract and, on recursive edges, the child contract, the observation
at that child and the search progress inequality. -/
def splayCertifiedInduction (key : Nat → Nat) (query : Nat) :=
    certified_fold% via (branch_steps% (splayInduction key query) using
    [search_left_left key query, search_left_right key query,
     search_right_left key query, search_right_right key query]
    deriving [SearchDescent.progress]) returning (SplayTotal key query) by
  all_goals apply certify
  case empty => exact fun _ _ _ _ _ => .nil
  case hit z a b e => exact fun _ _ _ _ h => .of_eq h.represented e.symm
  case leftEnd z b g => exact fun _ _ _ _ h => .left_nil h.represented g
  case rightEnd z a g => exact fun _ _ _ _ h => .right_nil h.represented g
  case leftHit z b g y x c e =>
    exact fun _ _ _ _ h =>
      .left_eq h.represented h.unique h.keysLeft h.keysRight h.leftRight g e.symm
  case rightHit z a g y c x e =>
    exact fun _ _ _ _ h =>
      .right_eq h.represented h.unique h.keysLeft h.keysRight h.leftRight g e.symm
  case leftLeft z b g y x c f ih _ _ =>
    exact fun keys left right _ h =>
      AccessResult.zig_zig_left key keys left right z y x c b
        h.represented h.unique h.keysLeft h.keysRight h.leftRight g f
        (ih.access h.leftChild.leftChild)
  case leftRight z b g y x c f ih _ _ =>
    exact fun keys left right _ h =>
      AccessResult.zig_zag_left key keys left right z y x c b
        h.represented h.unique h.keysLeft h.keysRight h.leftRight g f
        (ih.access h.leftChild.rightChild)
  case rightLeft z a g y c x f ih _ _ =>
    exact fun keys left right _ h =>
      AccessResult.zig_zag_right key keys left right z y a c x
        h.represented h.unique h.keysLeft h.keysRight h.leftRight g f
        (ih.access h.rightChild.leftChild)
  case rightRight z a g y c x f ih _ _ =>
    exact fun keys left right _ h =>
      AccessResult.zig_zig_right key keys left right z y a c x
        h.represented h.unique h.keysLeft h.keysRight h.leftRight g f
        (ih.access h.rightChild.rightChild)

/-- The same `Input`/`Post` contract is callable by source and compiler rules.
Selecting the source contract as the observation requires no machine assumptions. -/
theorem splay_total (key : Nat → Nat) (query : Nat) (tree : Tree Nat) :
    Implementation.splay_contract
    (fun keys left right currentRoot currentQuery heap =>
      currentRoot = root tree ∧ currentQuery = query ∧ Input key keys left right tree heap)
    (fun keys left right _ _ => Post key keys left right query tree) := by
  change SplayTotal key query tree
  induction tree using splayCertifiedInduction key query <;> assumption

/-- Every uniquely represented finite tree admits a successful splay access.
The recursive hypotheses range over strictly smaller original subtrees, not
fuel, available stack space or a proposed cost. -/
theorem splay_eval (key : Nat → Nat) (keys left right : Buffer .nat) (query : Nat)
    (tree : Tree Nat) {heap : Heap} (represented : Rep key keys left right heap tree)
    (unique : tree.inorder.Nodup)
    (keysLeft : keys.Disjoint left) (keysRight : keys.Disjoint right)
    (leftRight : left.Disjoint right) :
    AccessResult key keys left right query tree heap := by
  exact SplayTotal.access (splay_total key query tree)
    ⟨represented, unique, keysLeft, keysRight, leftRight⟩

/-- The ordinary source contract: a legal represented input terminates without
fault and satisfies the shared mathematical and storage postcondition.
`Post.access` exposes inorder/search correctness; `Access.ordered`, `Access.nodup`
and `Post.keys_contents` give the usual BST, identity and key-array consequences. -/
theorem splay_correct (key : Nat → Nat) (keys left right : Buffer .nat) (query : Nat)
    (tree : Tree Nat) (initial : Heap) :
    ⦃fun heap => ⌜heap = initial ∧ Input key keys left right tree heap⌝⦄
      Implementation.splay keys left right (root tree) query
    ⦃⇓ result finish => ⌜Post key keys left right query tree initial result finish⌝⦄ := by
  apply (triple_iff_eval _ _ _).mpr
  rintro heap ⟨same, input⟩
  subst heap
  obtain ⟨final, finish, executed, finalRep, trace, preserved⟩ :=
    splay_eval key keys left right query tree input.represented input.unique
      input.keysLeft input.keysRight input.leftRight
  exact ⟨root final, finish, executed, final, rfl, finalRep, trace, preserved⟩

-- A represented empty tree needs no reads for costing, even if all
-- three handles alias. The functional contract still demands separation.
example (key : Nat → Nat) (h : Heap) :
    let xs : Buffer .nat := ⟨0, 0, 1⟩
    Rep key xs xs xs h .nil ∧ ¬ Input key xs xs xs .nil h := by
  intro xs
  refine ⟨.nil, fun input => ?_⟩
  exact input.keysLeft.location_ne (index := 0) (otherIndex := 0)
    (Nat.zero_lt_succ 0) (Nat.zero_lt_succ 0) rfl

-- Even knowing the postcondition does not move execution to another heap.
example {key : Nat → Nat} {query : Nat} {tree : Tree Nat}
    {keys left right : Buffer .nat} {h f : Heap} {v : Nat}
    (call : CallEvidence Implementation.program Implementation.splayId
      (Implementation.splay_args keys left right (root tree) query) h v f)
    (input : Input key keys left right tree h) :
    Post key keys left right query tree h v f := by
  fail_if_success
    have stale : Implementation.splay keys left right (root tree) query f =
        Part.some (.ok v, f) := call.success
  fail_if_success
    exact call.post (splay_total key query tree) ⟨rfl, rfl, input.represented⟩
  exact call.post (splay_total key query tree) ⟨rfl, rfl, input⟩

end Complexity.Language.Examples.Splay

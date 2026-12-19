/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Examples.Language.ExchangeViewsCompiled
import Examples.Language.OfferCompiled

/-!
# Two writes through overlapping views

[Reconstruct a view](ComplexityDocs/Verification/UpdatedView.html) ·
[Mixed call costs](ComplexityDocs/Verification/FragmentCalls.html) ·
[Read evidence](ComplexityDocs/Verification/ReadEvidence.html)

In [the source proof](##Examples.Language.ExchangeViews), `changed`
records the first update. `changed.contents_after right` gives the whole
second array in the intermediate heap. Two locations alias exactly when
their objects and absolute offsets agree. This also covers equal addresses
with different indices.

[The compiled proof](##Examples.Language.ExchangeViewsCompiled) supplies
the caller's source theorem once. `ram_source_arena_walk` derives the
two cell ranges and keeps each index range for later calls. The short
form `ram_source_arena_call measured using … carrying total as seen, next`
keeps the callee observation and the proof of the next statement. A
standalone call discards its return value and keeps the real heap. The
price includes the sequence overhead and each nested initialization.
-/

namespace ComplexityDocs.Verification.ExchangeViews

open Complexity.Language Ram.LanguageCompiler

section

open Complexity.Language.Examples.BorrowedWrite

private def h : Heap := ⟨#[.buffer .nat #[10, 20, 30, 40]]⟩
private def xs : Buffer .nat := ⟨0, 0, 3⟩
private def ys : Buffer .nat := ⟨0, 1, 3⟩

private theorem left : xs.Contents h #[10, 20, 30] :=
  ⟨#[10, 20, 30, 40], rfl, by decide, rfl⟩

private theorem right : ys.Contents h #[20, 30, 40] :=
  ⟨#[10, 20, 30, 40], rfl, by decide, rfl⟩

/-- Equal indices here refer to two different physical cells. -/
example : ∃ finish, Pair.exchange xs ys 1 1 h = Part.some (.ok (), finish) ∧
    xs.Contents finish #[10, 30, 20] ∧ ys.Contents finish #[30, 20, 40] ∧
    ¬ ys.Contents finish #[20, 30, 40] := by
  obtain ⟨_, finish, ran, _, _, first, second, _⟩ :=
    (Pair.exchange_total_iff _ _).mp (exchange_total #[10, 20, 30] #[20, 30, 40])
      xs ys 1 1 h ⟨left, by decide, right, by decide⟩
  have now : ys.Contents finish #[30, 20, 40] := second
  refine ⟨finish, ran, first, now, fun stale => ?_⟩
  exact (by decide : (#[30, 20, 40] : Array Nat) ≠ #[20, 30, 40]) (now.unique stale)

/-- Two different indices here refer to the very same physical cell. -/
example : ∃ finish, Pair.exchange xs ys 1 0 h = Part.some (.ok (), finish) ∧
    xs.Contents finish #[10, 20, 30] ∧ ys.Contents finish #[20, 30, 40] := by
  obtain ⟨_, finish, ran, _, _, first, second, _⟩ :=
    (Pair.exchange_total_iff _ _).mp (exchange_total #[10, 20, 30] #[20, 30, 40])
      xs ys 1 0 h ⟨left, by decide, right, by decide⟩
  exact ⟨finish, ran, first, second⟩

end

/-!
The same view rule prepares an independent conditional-update client.
Its first helper can skip the write. Even when the second reader overlaps
the destination, its input is determined by the original observations.
This example uses the fixed-heap execution interface.
-/

open Complexity.Language.Examples.Offer

example {w limit : Nat} {placement : Nat → Ram.Word w}
    {entry : Ram.Source.State w} {h : Heap} {xs ys : Buffer .nat} {i j v : Nat}
    {a b : Array Nat}
    (launch : FunctionLaunch Ops.program Ops.relayId 1 limit placement
      (Ops.relay_args xs ys i j v) h entry)
    (left : xs.Contents h a) (hi : i < a.size)
    (right : ys.Contents h b) (hj : j < b.size) :
    ∃ outcome : FunctionExecution Ops.program Ops.relayId limit placement
        (Ops.relay_args xs ys i j v) h entry,
      result a (xs.afterStore i (min a[i] v) ys b) xs ys i j v h outcome.value outcome.heap ∧
      outcome.result.steps ≤ relayBudget.steps := by
  apply relay_run launch
  refine ⟨left, hi, hj.trans_eq (Buffer.size_afterStore xs i (min a[i] v) ys b).symm, ?_⟩
  rintro _ _ ⟨_, rfl, update⟩
  exact update.contents_after right

end ComplexityDocs.Verification.ExchangeViews

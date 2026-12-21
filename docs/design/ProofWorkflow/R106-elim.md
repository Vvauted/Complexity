# R106 native induction on a successful invocation

**Checked on Lean 4.28.0-rc1.** Use a proof-dependent motive and put
the five implicit targets before the explicit success proof. A private
theorem on the actual `MixedTable.Ops.smaller` source action accepted
`induction success using smaller.induct_eval` without explicit indices.

```lean
theorem smaller.induct_eval
    (motive : ∀ a b (initial : Heap) (value : Nat) (final : Heap),
      smaller a b initial = Part.some (.ok value, final) → Prop)
    (left : ∀ a b initial (le : a ≤ b), motive a b initial a initial (selectLeft a b initial le))
    (right : ∀ a b initial (gt : ¬ a ≤ b), motive a b initial b initial (selectRight a b initial gt))
    {a b : Nat} {initial : Heap} {value : Nat} {final : Heap}
    (success : smaller a b initial = Part.some (.ok value, final)) :
    motive a b initial value final success
```

The two branch equations `selectLeft` and `selectRight` were proved from
`smaller_eq` and `simp [source_eval, …]`. Injectivity of `Part.some`,
the result pair and `Except.ok` identifies the return and heap in each
case. The handlers expose just the raw inputs, initial heap and decision.
No registration or tactic extension was needed.

```lean
  induction success using smaller.induct_eval with
  | left a b h le => exact ⟨(min_eq_left le).symm, rfl⟩
  | right a b h gt => exact ⟨(min_eq_right (Nat.le_of_not_ge gt)).symm, rfl⟩
```

This proved `value = min a b ∧ final = initial`. Both the eliminator
and its client reported only `propext`, `Classical.choice` and `Quot.sound`.

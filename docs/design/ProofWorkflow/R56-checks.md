# R56. Shared unit prices for two subproblems

## Design and existing interface

The independent check uses arbitrary call targets in a symbolic program.
The author supplies `m + n + 1 ≤ parent` and proves that one unit covers
both fixed call charges and the remaining work. A second calculation
places the unit on the right of each rank. This checks arithmetic after
call composition in the 25/25/20/15/10/5 reference mix. The coordinator
owns the arithmetic pass. These checks do not use a recursive application
or add an algorithm.

In isolated WSL scratch the existing `ram_bound` failed on the two
orientations of the symbolic price and on a mixed-order expression.
The `omega` diagnostics treated the three products as separate quantities.
The same public interface closed the two intended comparisons, including
the actual `callCost` terms, after supplying `Nat.mul_le_mul_left` or
`Nat.mul_le_mul_right` on progress and simplifying with distributivity
and the unit law. These manual proofs were confined to scratch.

## Chapter obligations

The three private theorems are the checks themselves. No helper lemma or
price adapter supplies scaled progress. The negative cases remove progress,
allow an extra instruction beyond the unit, or leave the intermediate
bound of `Nat.le_trans` open. Target guards retain the original products
and calls on failure. The original encoder proofs, coefficients, domains
and stack comparisons remain unchanged. Proving the rank inequality and
the fixed allowance stays with the author. No source, representation or
depth result follows from these work comparisons.

## Public build validation

The updated public pass proved `twoCalls` and `rankFirst` directly with
`ram_bound`. Each negative control passed. In `mixedPrices`, the parent
reserves an extra unit explicitly. One child writes its price on the
opposite side. On the initial build unhinted synthesis failed there
and `ram_bound [Nat.mul_comm unit n]` succeeded. Another scratch check
passed with strict progress `m + n < parent` and an opaque price `price k`.

The chapter initially passed with a warning about unreachable
`all_goals omega` after `ram_source_cost (n)` in `unitsCost`. Removing that
unused line left a clean final check. All checks ran sequentially with
`lean -j2 -R docs` for the manual, `LEAN_NUM_THREADS=1`, the public pinned
Lean path and the exclusive slot 2 lock in isolated WSL scratch
`agents/r56-checks`. No settings changed.

Scratch `#print axioms` reported `[propext, Quot.sound]` for `rankFirst` and
`mixedPrices`. It reported `[propext, Classical.choice, Quot.sound]` for
`twoCalls`, `unitsCost`, `packPair`, `checkDomain` and `checkLimits`.

## Mixed products and local progress

After publication of the mixed-orientation and local metavariable fixes,
three scratch checks passed without hints. They covered parent prices on
both sides, strict and non-strict progress, and a local
`have progress := Nat.succ_le_of_lt descent` with `descent` then cleared.
The missing-progress and missing-allowance controls still failed to close.
The existing `mixedPrices` proof now uses plain `ram_bound`. The complete
chapter passed again with unchanged axiom sets for the three arithmetic
checks, `packPair`, `checkDomain` and `checkLimits`.

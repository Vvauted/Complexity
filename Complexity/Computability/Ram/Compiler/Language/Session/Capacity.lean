/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Computability.Ram.Compiler.Language.Session.TimeBound

/-!
# One width overhead for both session entries

The initializer and callback can have different code lengths and call depths.
Their capacities use the same word width and public stack base. The argument
works with the configuration or history width scale and requires no independent
input representation for the private state passed to a callback.
-/

namespace Complexity.Language.Session

open Ram.LanguageCompiler

variable {configuration request : List Ty} {response : Ty}
variable (session : Session configuration request response)

/-- A fixed multiplier overhead covering both compiled entry points and the
larger of the two stack reservations. -/
def capacityOverhead (initDepth stepDepth : Nat) : Nat :=
  Nat.log2 (max
    (max (lowerCode session.program session.init).length
      (lowerCode session.program session.step).length)
    ((max initDepth stepDepth + 1) * Ram.ABI.frameSize (programControl session.program))) + 1

/-- Any admitted width with at least this overhead fits both entries at the
specified depths. Value ranges, call nesting and heap space still need proofs. -/
theorem capacity_of_le (initDepth stepDepth : Nat) {overhead w : Nat} {words : Array Nat}
    (large : session.capacityOverhead initDepth stepDepth ≤ overhead)
    (admitted : ArrayFunction.width overhead words ≤ w) :
    FunctionCapacity session.program session.init w initDepth
      (Ram.LanguageCompiler.ArrayFunction.heapLimit w) ∧
    FunctionCapacity session.program session.step w stepDepth
      (Ram.LanguageCompiler.ArrayFunction.heapLimit w) := by
  let code := max (lowerCode session.program session.init).length
    (lowerCode session.program session.step).length
  let frame := Ram.ABI.frameSize (programControl session.program)
  let needed := max code ((max initDepth stepDepth + 1) * frame)
  let limit := Ram.LanguageCompiler.ArrayFunction.heapLimit w
  have width : overhead + 1 ≤ w :=
    (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans admitted
  have positive : 0 < w := by omega
  have fits : needed < limit := by
    change Nat.log2 needed + 1 ≤ overhead at large
    exact (Nat.lt_log2_self (n := needed)).trans_le
      (Nat.pow_le_pow_right (by decide) (show Nat.log2 needed + 1 ≤ w - 1 by omega))
  have codeFits : code < 2 ^ w :=
    (Nat.le_max_left _ _).trans_lt (fits.trans
      (Ram.LanguageCompiler.ArrayFunction.heapLimit_lt_word positive))
  have stackFits {depth : Nat} (small : depth ≤ max initDepth stepDepth) :
      limit + (depth + 1) * frame < 2 ^ w := by
    have below : (depth + 1) * frame < limit :=
      (Nat.mul_le_mul_right frame (Nat.add_le_add_right small 1)).trans_lt
        ((Nat.le_max_right _ _).trans_lt fits)
    calc
      _ < limit + limit := Nat.add_lt_add_left below _
      _ = 2 ^ (w - 1 + 1) := (Nat.two_pow_succ _).symm
      _ = 2 ^ w := by rw [Nat.sub_add_cancel positive]
  exact ⟨⟨positive, (Nat.le_max_left _ _).trans_lt codeFits, stackFits (Nat.le_max_left _ _)⟩,
    ⟨positive, (Nat.le_max_right _ _).trans_lt codeFits, stackFits (Nat.le_max_right _ _)⟩⟩

end Complexity.Language.Session

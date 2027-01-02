import Mathlib.Tactic

/-!
# R1149 Step 2: Pohlig-Hellman Largest-Prime-Factor Work Conservation
(`ECDLP.R1149.H2`)

Target setting: general prime-field elliptic curves
`E/F_p : y^2 = x^3 + a x + b` (`p > 3`, `4a^3 + 27b^2 ≠ 0 mod p`) of full
group order `N = h * r`, with prime subgroup order `r`.  A Pohlig-Hellman
solver has prime-subgroup work `W_r` satisfying `r ≤ c * W_r^2`, cofactor
work `W_cof`, CRT recombination overhead `C_crt`, and total work
`W_ph ≥ W_r + (W_cof + C_crt)`.

`H2` proves the three natural-number conservation bounds:

* `r ≤ c * W_ph^2`;
* `r + c * (W_cof + C_crt)^2 ≤ c * W_ph^2` (cofactor/CRT overhead absorbed);
* `N ≤ c * h * W_ph^2` (full-order bound).

The subgroup work floor `r ≤ c * W_r^2` is an explicit hypothesis; the
result is algebraic monotone work accounting, not an independent
generic-group lower bound or ECDLP security claim.

Evidence status: **proved** algebraic work conservation (Lean 4, zero
`sorry`, standard axioms only).
-/

namespace ECDLP
namespace R1149

/-- `ECDLP.R1149.H2`: Pohlig-Hellman largest-prime-factor work
conservation with cofactor and CRT overhead absorption. -/
theorem H2 (N r h c W_r W_cof C_crt W_ph : Nat)
    (hN : N = h * r)
    (hWr : r ≤ c * W_r ^ 2)
    (hWph : W_r + (W_cof + C_crt) ≤ W_ph) :
    r ≤ c * W_ph ^ 2 ∧
      r + c * (W_cof + C_crt) ^ 2 ≤ c * W_ph ^ 2 ∧
      N ≤ c * h * W_ph ^ 2 := by
  set W_rest : Nat := W_cof + C_crt with hWrest
  have hWr_le_sum : W_r ≤ W_r + W_rest := Nat.le_add_right W_r W_rest
  have hWr_le_ph : W_r ≤ W_ph := le_trans hWr_le_sum hWph
  have hSq : W_r ^ 2 ≤ W_ph ^ 2 := Nat.pow_le_pow_left hWr_le_ph 2
  have hFirst : r ≤ c * W_ph ^ 2 :=
    le_trans hWr (Nat.mul_le_mul_left c hSq)
  have hSumSq : (W_r + W_rest) ^ 2 ≤ W_ph ^ 2 :=
    Nat.pow_le_pow_left hWph 2
  have hSquares : W_r ^ 2 + W_rest ^ 2 ≤ (W_r + W_rest) ^ 2 := by
    have hExp : (W_r + W_rest) ^ 2 =
        W_r ^ 2 + W_rest ^ 2 + 2 * W_r * W_rest := by ring
    rw [hExp]
    exact Nat.le_add_right _ _
  have hMulSquares : c * W_r ^ 2 + c * W_rest ^ 2 ≤
      c * (W_r + W_rest) ^ 2 := by
    calc
      c * W_r ^ 2 + c * W_rest ^ 2 = c * (W_r ^ 2 + W_rest ^ 2) := by ring
      _ ≤ c * (W_r + W_rest) ^ 2 := Nat.mul_le_mul_left c hSquares
  have hStep : r + c * W_rest ^ 2 ≤
      c * W_r ^ 2 + c * W_rest ^ 2 :=
    Nat.add_le_add_right hWr (c * W_rest ^ 2)
  have hAbsorb : r + c * W_rest ^ 2 ≤ c * (W_r + W_rest) ^ 2 :=
    le_trans hStep hMulSquares
  have hSecond : r + c * W_rest ^ 2 ≤ c * W_ph ^ 2 :=
    le_trans hAbsorb (Nat.mul_le_mul_left c hSumSq)
  have hThird : N ≤ c * h * W_ph ^ 2 := by
    rw [hN]
    calc
      h * r ≤ h * (c * W_ph ^ 2) := Nat.mul_le_mul_left h hFirst
      _ = c * h * W_ph ^ 2 := by ring
  exact ⟨hFirst, hSecond, hThird⟩

/-- Alias `main` for `ECDLP.R1149.H2`. -/
theorem main (N r h c W_r W_cof C_crt W_ph : Nat)
    (hN : N = h * r)
    (hWr : r ≤ c * W_r ^ 2)
    (hWph : W_r + (W_cof + C_crt) ≤ W_ph) :
    r ≤ c * W_ph ^ 2 ∧
      r + c * (W_cof + C_crt) ^ 2 ≤ c * W_ph ^ 2 ∧
      N ≤ c * h * W_ph ^ 2 :=
  H2 N r h c W_r W_cof C_crt W_ph hN hWr hWph

end R1149
end ECDLP

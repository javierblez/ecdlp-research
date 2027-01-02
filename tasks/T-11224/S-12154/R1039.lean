import Mathlib.Tactic

/-!
# R1039 Step 2: `G_6`-quotient Pedersen binding-breaker work conservation
(`ECDLP.R1039.H2`)

## Target family

Prime-order `j = 0` CM elliptic curves
`E_b / F_p : y^2 = x^3 + b` over pseudo-Mersenne primes
`p = 2^k - c ≡ 1 (mod 3)` (`a = 0`, `b != 0`), prime order
`r = #E_b(F_p) > 3`, cofactor `h = 1`, and `G_6 = <-1, phi>`.

## Model

A Pedersen commitment binding adversary has per-attempt work
`W_bind`, amplification multiplier `K >= 1`, and scalar-extraction
overhead `C_ext`.  From the `G_6`-quotient ECDLP lower bound
`r - 1 <= 6 c W_tot^2` and total reduction work
`W_tot <= K W_bind + C_ext`, `H2` proves

* `r - 1 <= 6 c (K W_bind + C_ext)^2`, and
* `C_ext <= K W_bind -> r - 1 <= 24 c K^2 W_bind^2`.

The `G_6` factor `6`, amplification multiplier `K`, and extraction
overhead `C_ext` are isolated explicitly.

Evidence label: **proved** algebraic work conservation (Lean 4, zero
`sorry`, standard axioms only).
-/

namespace ECDLP
namespace R1039

/-- Prime-field `j = 0` CM curve parameters
`E_b / F_p : y^2 = x^3 + b` with `p = 2^k - c ≡ 1 (mod 3)`, prime order
`r > 3`, and cofactor `h = 1`. -/
structure CurveParams where
  k : Nat
  c : Nat
  b : Nat
  p : Nat
  r : Nat
  h : Nat
  p_prime : Nat.Prime p
  p_eq : p = 2 ^ k - c
  p_mod_three : p % 3 = 1
  b_nonzero : (b : ZMod p) ≠ 0
  r_prime : Nat.Prime r
  r_gt_three : 3 < r
  h_eq : h = 1

/-- `ECDLP.R1039.H2`: `G_6`-quotient Pedersen binding-breaker work
conservation. -/
theorem H2 (r c W_tot W_bind C_ext K : Nat)
    (hBound : r - 1 <= 6 * c * W_tot ^ 2)
    (hTot : W_tot <= K * W_bind + C_ext) :
    r - 1 <= 6 * c * (K * W_bind + C_ext) ^ 2 ∧
      (C_ext <= K * W_bind → r - 1 <= 24 * c * K ^ 2 * W_bind ^ 2) := by
  have hSq : W_tot ^ 2 <= (K * W_bind + C_ext) ^ 2 :=
    Nat.pow_le_pow_left hTot 2
  have hMul : 6 * c * W_tot ^ 2 <= 6 * c * (K * W_bind + C_ext) ^ 2 :=
    Nat.mul_le_mul_left (6 * c) hSq
  have hGeneral : r - 1 <= 6 * c * (K * W_bind + C_ext) ^ 2 :=
    le_trans hBound hMul
  have hCollapse : C_ext <= K * W_bind →
      r - 1 <= 24 * c * K ^ 2 * W_bind ^ 2 := by
    intro hCext
    have hSum : K * W_bind + C_ext <= K * W_bind + K * W_bind :=
      Nat.add_le_add_left hCext (K * W_bind)
    have hSumEq : K * W_bind + K * W_bind = 2 * K * W_bind := by ring
    have hSumLe : K * W_bind + C_ext <= 2 * K * W_bind := by
      rwa [hSumEq] at hSum
    have hWle : W_tot <= 2 * K * W_bind := le_trans hTot hSumLe
    have hSq2 : W_tot ^ 2 <= (2 * K * W_bind) ^ 2 :=
      Nat.pow_le_pow_left hWle 2
    have hMul2 : 6 * c * W_tot ^ 2 <= 6 * c * (2 * K * W_bind) ^ 2 :=
      Nat.mul_le_mul_left (6 * c) hSq2
    have hEq : 6 * c * (2 * K * W_bind) ^ 2 = 24 * c * K ^ 2 * W_bind ^ 2 := by
      ring
    have hFinal : r - 1 <= 6 * c * (2 * K * W_bind) ^ 2 :=
      le_trans hBound hMul2
    rwa [hEq] at hFinal
  exact ⟨hGeneral, hCollapse⟩

/-- Alias `main` for `ECDLP.R1039.H2`. -/
theorem main (r c W_tot W_bind C_ext K : Nat)
    (hBound : r - 1 <= 6 * c * W_tot ^ 2)
    (hTot : W_tot <= K * W_bind + C_ext) :
    r - 1 <= 6 * c * (K * W_bind + C_ext) ^ 2 ∧
      (C_ext <= K * W_bind → r - 1 <= 24 * c * K ^ 2 * W_bind ^ 2) :=
  H2 r c W_tot W_bind C_ext K hBound hTot

end R1039
end ECDLP

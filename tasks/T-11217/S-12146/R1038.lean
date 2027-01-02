import Mathlib.Tactic

/-!
# R1038 Step 2: `G_6`-quotient Forking-Lemma rewinding conservation
(`ECDLP.R1038.H2`)

## Target family

Prime-order `j = 0` CM curves
`E_b / F_p : y^2 = x^3 + b` (`a = 0`, `b != 0`) over pseudo-Mersenne primes
`p = 2^k - c ≡ 1 (mod 3)`, prime order `r = #E_b(F_p) > 3`, cofactor
`h = 1`, order-`3` endomorphism `phi(x, y) = (beta x, y)`, and
`G_6 = <-1, phi>`.

## Rewinding work model

* `G_6`-quotient ECDLP lower bound: `r - 1 <= 6 c W_tot^2`;
* total extraction work: `W_tot <= W_fork + C_ext`;
* two-run Forking-Lemma rewinding bound: `W_fork <= 2 K W_prover`.

`H2` proves the general bound
`r - 1 <= 6 c (2 K W_prover + C_ext)^2` and, when extraction cost is
dominated by two-run rewinding (`C_ext <= 2 K W_prover`), the collapse
`r - 1 <= 96 c K^2 W_prover^2`.

Evidence label: **proved** algebraic cost conservation (Lean 4, zero
`sorry`, standard axioms only).
-/

namespace ECDLP
namespace R1038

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

/-- `ECDLP.R1038.H2`: `G_6`-quotient Forking-Lemma rewinding
conservation. -/
theorem H2 (r c W_tot W_fork C_ext K W_prover : Nat)
    (hBound : r - 1 <= 6 * c * W_tot ^ 2)
    (hTot : W_tot <= W_fork + C_ext)
    (hFork : W_fork <= 2 * K * W_prover) :
    r - 1 <= 6 * c * (2 * K * W_prover + C_ext) ^ 2 ∧
      (C_ext <= 2 * K * W_prover →
        r - 1 <= 96 * c * K ^ 2 * W_prover ^ 2) := by
  have hForkTot : W_fork + C_ext <= 2 * K * W_prover + C_ext :=
    Nat.add_le_add_right hFork C_ext
  have hWle : W_tot <= 2 * K * W_prover + C_ext :=
    le_trans hTot hForkTot
  have hSq : W_tot ^ 2 <= (2 * K * W_prover + C_ext) ^ 2 :=
    Nat.pow_le_pow_left hWle 2
  have hMul : 6 * c * W_tot ^ 2 <=
      6 * c * (2 * K * W_prover + C_ext) ^ 2 :=
    Nat.mul_le_mul_left (6 * c) hSq
  have hGeneral : r - 1 <= 6 * c * (2 * K * W_prover + C_ext) ^ 2 :=
    le_trans hBound hMul
  have hCollapse : C_ext <= 2 * K * W_prover →
      r - 1 <= 96 * c * K ^ 2 * W_prover ^ 2 := by
    intro hCext
    have hSum : 2 * K * W_prover + C_ext <=
        2 * K * W_prover + 2 * K * W_prover :=
      Nat.add_le_add_left hCext (2 * K * W_prover)
    have hSumEq : 2 * K * W_prover + 2 * K * W_prover =
        4 * K * W_prover := by ring
    have hSumLe : 2 * K * W_prover + C_ext <= 4 * K * W_prover := by
      rwa [hSumEq] at hSum
    have hWle4 : W_tot <= 4 * K * W_prover := le_trans hWle hSumLe
    have hSq4 : W_tot ^ 2 <= (4 * K * W_prover) ^ 2 :=
      Nat.pow_le_pow_left hWle4 2
    have hMul4 : 6 * c * W_tot ^ 2 <=
        6 * c * (4 * K * W_prover) ^ 2 :=
      Nat.mul_le_mul_left (6 * c) hSq4
    have hEq : 6 * c * (4 * K * W_prover) ^ 2 =
        96 * c * K ^ 2 * W_prover ^ 2 := by ring
    have hFinal : r - 1 <= 6 * c * (4 * K * W_prover) ^ 2 :=
      le_trans hBound hMul4
    rwa [hEq] at hFinal
  exact ⟨hGeneral, hCollapse⟩

/-- Alias `main` for `ECDLP.R1038.H2`. -/
theorem main (r c W_tot W_fork C_ext K W_prover : Nat)
    (hBound : r - 1 <= 6 * c * W_tot ^ 2)
    (hTot : W_tot <= W_fork + C_ext)
    (hFork : W_fork <= 2 * K * W_prover) :
    r - 1 <= 6 * c * (2 * K * W_prover + C_ext) ^ 2 ∧
      (C_ext <= 2 * K * W_prover →
        r - 1 <= 96 * c * K ^ 2 * W_prover ^ 2) :=
  H2 r c W_tot W_fork C_ext K W_prover hBound hTot hFork

end R1038
end ECDLP

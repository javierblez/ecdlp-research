import Mathlib

namespace R86_2_GLVDecomposition

/-- Exact GLV scalar decomposition soundness:
if `φ(P) = lam • P`, `r • P = 0`, and `k1 + k2 * lam ≡ k [ZMOD r]`,
then `k1 • P + k2 • φ(P) = k • P`. -/
theorem glv_decomposition_sound
    {G : Type*} [AddCommGroup G] (P : G) (phi : G →+ G) (lam r k k1 k2 : ℤ)
    (hphi : phi P = lam • P)
    (hord : r • P = 0)
    (hcong : k1 + k2 * lam ≡ k [ZMOD r]) :
    k1 • P + k2 • phi P = k • P := by
  have hdvd : r ∣ k - (k1 + k2 * lam) := Int.modEq_iff_dvd.mp hcong
  rcases hdvd with ⟨q, hq⟩
  have hlin : k1 + k2 * lam = k + (-q) * r := by linarith
  rw [hphi, smul_smul, ← add_zsmul, hlin, add_zsmul, mul_zsmul, hord, smul_zero, add_zero]

/-- Exact Babai box-to-Eisenstein distortion bound over `ℚ`:
if `|a1| ≤ B` and `|a2| ≤ B`, then `a1^2 - a1*a2 + a2^2 ≤ 3 * B^2`. -/
theorem babai_eisenstein_distortion (a1 a2 B : ℚ) (hB : 0 ≤ B)
    (h1 : |a1| ≤ B) (h2 : |a2| ≤ B) :
    a1 ^ 2 - a1 * a2 + a2 ^ 2 ≤ 3 * B ^ 2 := by
  have hs1 : a1 ^ 2 ≤ B ^ 2 := by
    have := mul_self_le_mul_self (abs_nonneg a1) h1
    simpa [sq, sq_abs] using this
  have hs2 : a2 ^ 2 ≤ B ^ 2 := by
    have := mul_self_le_mul_self (abs_nonneg a2) h2
    simpa [sq, sq_abs] using this
  have hprod : -a1 * a2 ≤ B ^ 2 := by
    have hmul : |a1| * |a2| ≤ B * B := mul_le_mul h1 h2 (abs_nonneg a2) hB
    have habs : -a1 * a2 ≤ |a1 * a2| := by
      have := neg_le_abs (a1 * a2)
      linarith
    rw [abs_mul] at habs
    nlinarith
  linarith

end R86_2_GLVDecomposition

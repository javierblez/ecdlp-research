import Mathlib.Tactic

namespace ECDLP.R360J0

private lemma eq_inv_of_mul_eq_one {F : Type*} [Field F] (a b : F)
    (h : a * b = 1) : a = b⁻¹ := by
  have hb0 : b ≠ 0 := by
    intro hb
    rw [hb, mul_zero] at h
    exact zero_ne_one h
  calc a = a * 1 := (mul_one a).symm
    _ = a * (b * b⁻¹) := by rw [mul_inv_cancel₀ hb0]
    _ = (a * b) * b⁻¹ := by ring
    _ = b⁻¹ := by rw [h, one_mul]

/-- `ECDLP.R360J0.H2`: if `g^{p^6 + 1} = 1` in a field, then the
`F_{p^6}`-Frobenius power is exact multiplicative inversion:
`g^{p^6} = g^{-1}`. -/
theorem H2 {F : Type*} [Field F] (g : F) (p : ℕ)
    (hg : g ^ (p ^ 6 + 1) = 1) :
    g ^ (p ^ 6) = g⁻¹ := by
  have hmul : g ^ (p ^ 6) * g = 1 := by
    rw [← pow_succ]
    exact hg
  exact eq_inv_of_mul_eq_one (g ^ (p ^ 6)) g hmul

/-- General exponent form of the same unitary conjugation-inversion law:
if `g^{e+1} = 1`, then `g^e = g^{-1}`. -/
theorem unitary_conjugation_inversion {F : Type*} [Field F] (g : F) (e : ℕ)
    (hg : g ^ (e + 1) = 1) : g ^ e = g⁻¹ := by
  have hmul : g ^ e * g = 1 := by
    rw [← pow_succ]
    exact hg
  exact eq_inv_of_mul_eq_one (g ^ e) g hmul

end ECDLP.R360J0

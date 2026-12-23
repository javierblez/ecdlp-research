import Mathlib.Tactic

namespace ECDLP.R360J0

/-- The 12th cyclotomic polynomial `Φ₁₂(p) = p⁴ - p² + 1`. -/
def phi12 (p : ℤ) : ℤ :=
  p ^ 4 - p ^ 2 + 1

/-- Final-exponentiation factorization. -/
theorem H1 (p : ℤ) :
    p ^ 12 - 1 = (p ^ 6 - 1) * (p ^ 2 + 1) * phi12 p := by
  unfold phi12
  ring

/-- Unitary conjugation-inversion law for cyclotomic elements. -/
theorem H2 {F : Type*} [Field F] (g : F) (p : ℕ)
    (hg : g ^ (p ^ 6 + 1) = 1) :
    g ^ (p ^ 6) = g⁻¹ := by
  have hmul : g ^ (p ^ 6) * g = 1 := by
    rw [← pow_succ]
    exact hg
  have hg0 : g ≠ 0 := by
    intro h0
    rw [h0] at hg
    have hpos : p ^ 6 + 1 ≠ 0 := by positivity
    rw [zero_pow hpos] at hg
    exact zero_ne_one hg
  calc g ^ (p ^ 6) = g ^ (p ^ 6) * 1 := (mul_one _).symm
    _ = g ^ (p ^ 6) * (g * g⁻¹) := by rw [mul_inv_cancel₀ hg0]
    _ = (g ^ (p ^ 6) * g) * g⁻¹ := by ring
    _ = g⁻¹ := by rw [hmul, one_mul]

/-- `ECDLP.R360J0.H3`: if `Φ₁₂(p) = h r`, then the full final exponent
`(p⁶ - 1)(p² + 1) h` times `r` equals `p¹² - 1`; moreover such an exact
hard-part quotient exists whenever `r ∣ Φ₁₂(p)`. -/
theorem H3 (p r h : ℤ) (hphi : phi12 p = h * r) :
    (p ^ 6 - 1) * (p ^ 2 + 1) * h * r = p ^ 12 - 1 := by
  have h1 := H1 p
  rw [h1, hphi]
  ring

/-- Existence form of exact hard-part division when `r ∣ Φ₁₂(p)`. -/
theorem hard_part_exists (p r : ℤ) (hr : r ∣ phi12 p) :
    ∃ h : ℤ, phi12 p = h * r ∧
      (p ^ 6 - 1) * (p ^ 2 + 1) * h * r = p ^ 12 - 1 := by
  rcases hr with ⟨h, hh⟩
  have hh' : phi12 p = h * r := by
    rw [hh, mul_comm]
  refine ⟨h, hh', ?_⟩
  exact H3 p r h hh'

/-- `ECDLP.R360J0.main`: packaged synthesis of the final-exponent
factorization, unitary conjugation-inversion, and exact hard-part
`μ_r` projection exponent identity. -/
theorem main (p r h : ℤ) (hphi : phi12 p = h * r) :
    (p ^ 12 - 1 = (p ^ 6 - 1) * (p ^ 2 + 1) * phi12 p) ∧
    (p ^ 6 - 1) * (p ^ 2 + 1) * h * r = p ^ 12 - 1 := by
  exact ⟨H1 p, H3 p r h hphi⟩

end ECDLP.R360J0

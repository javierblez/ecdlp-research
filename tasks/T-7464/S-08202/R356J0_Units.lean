import Mathlib.Tactic

namespace ECDLP.R356J0

/-- Eisenstein norm `N(a + bω) = a² - ab + b²`. -/
def eNorm (a b : ℤ) : ℤ :=
  a ^ 2 - a * b + b ^ 2

/-- `ECDLP.R356J0.H2`: the exact six-unit classification in `ℤ[ω]`:
`N(a + bω) = 1` if and only if `a + bω` is one of
`±1, ±ω, ±ω² = ±(-1 - ω)`. -/
theorem H2 (a b : ℤ) (h : eNorm a b = 1) :
    (a = 1 ∧ b = 0) ∨ (a = -1 ∧ b = 0) ∨
    (a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = -1) ∨
    (a = -1 ∧ b = -1) ∨ (a = 1 ∧ b = 1) := by
  unfold eNorm at h
  have h4 : (2 * a - b) ^ 2 + 3 * b ^ 2 = 4 := by
    linear_combination 4 * h
  have hb2 : b ^ 2 ≤ 1 := by
    nlinarith [sq_nonneg (2 * a - b)]
  have hb_ge : -1 ≤ b := by
    nlinarith [sq_nonneg (b + 1)]
  have hb_le : b ≤ 1 := by
    nlinarith [sq_nonneg (b - 1)]
  interval_cases b
  · have hfac : a * (a + 1) = 0 := by linear_combination h
    rcases mul_eq_zero.mp hfac with h1 | h2
    · have : a = 0 := by omega
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨this, rfl⟩)))
    · have : a = -1 := by omega
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨this, rfl⟩))))
  · have hfac : (a - 1) * (a + 1) = 0 := by linear_combination h
    rcases mul_eq_zero.mp hfac with h1 | h2
    · have : a = 1 := by omega
      exact Or.inl ⟨this, rfl⟩
    · have : a = -1 := by omega
      exact Or.inr (Or.inl ⟨this, rfl⟩)
  · have hfac : a * (a - 1) = 0 := by linear_combination h
    rcases mul_eq_zero.mp hfac with h1 | h2
    · have : a = 0 := by omega
      exact Or.inr (Or.inr (Or.inl ⟨this, rfl⟩))
    · have : a = 1 := by omega
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨this, rfl⟩))))

end ECDLP.R356J0

import Mathlib.Tactic

namespace ECDLP.R356J0

/-- Eisenstein norm `N(a + bω) = a² - ab + b²`. -/
def eNorm (a b : ℤ) : ℤ :=
  a ^ 2 - a * b + b ^ 2

/-- Multiplication in `ℤ[ω]`. -/
def eMul (a b c d : ℤ) : ℤ × ℤ :=
  (a * c - b * d, a * d + b * c - b * d)

/-- Eisenstein norm multiplicativity. -/
theorem H1 (a b c d : ℤ) :
    eNorm (eMul a b c d).1 (eMul a b c d).2 = eNorm a b * eNorm c d := by
  unfold eNorm eMul
  ring

/-- Exact six-unit classification `N(a + bω) = 1`. -/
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

/-- `ECDLP.R356J0.H3`: nearest-Eisenstein Euclidean contraction bound.
If `D > 0`, `|2r₁| ≤ D`, and `|2r₂| ≤ D`, then
`4 N(r₁ + r₂ω) ≤ 3 D² < 4 D²`. -/
theorem H3 (D r1 r2 : ℤ) (hD : 0 < D)
    (h1 : |2 * r1| ≤ D) (h2 : |2 * r2| ≤ D) :
    4 * eNorm r1 r2 ≤ 3 * D ^ 2 ∧ 3 * D ^ 2 < 4 * D ^ 2 := by
  have hx := abs_le.mp h1
  have hy := abs_le.mp h2
  set x := 2 * r1
  set y := 2 * r2
  have hx2 : x ^ 2 ≤ D ^ 2 := by
    have hprod : 0 ≤ (D - x) * (D + x) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith
  have hy2 : y ^ 2 ≤ D ^ 2 := by
    have hprod : 0 ≤ (D - y) * (D + y) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith
  have hxy_abs : |x * y| ≤ D * D := by
    rw [abs_mul]
    exact mul_le_mul (abs_le.mpr hx) (abs_le.mpr hy) (abs_nonneg y)
      (by linarith)
  have hxy : -(D * D) ≤ x * y := (abs_le.mp hxy_abs).1
  have hQ : 4 * eNorm r1 r2 = x ^ 2 - x * y + y ^ 2 := by
    unfold eNorm
    simp only [x, y]
    ring
  constructor
  · rw [hQ]
    nlinarith
  · have hDsq : 0 < D ^ 2 := by positivity
    nlinarith

/-- `ECDLP.R356J0.main`: packaged synthesis of norm multiplicativity,
the six-unit classification, and the `3/4` Euclidean contraction bound. -/
theorem main (D r1 r2 : ℤ) (hD : 0 < D)
    (h1 : |2 * r1| ≤ D) (h2 : |2 * r2| ≤ D) :
    (∀ a b c d : ℤ,
      eNorm (eMul a b c d).1 (eMul a b c d).2 = eNorm a b * eNorm c d) ∧
    (∀ a b : ℤ, eNorm a b = 1 →
      (a = 1 ∧ b = 0) ∨ (a = -1 ∧ b = 0) ∨
      (a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = -1) ∨
      (a = -1 ∧ b = -1) ∨ (a = 1 ∧ b = 1)) ∧
    (4 * eNorm r1 r2 ≤ 3 * D ^ 2 ∧ 3 * D ^ 2 < 4 * D ^ 2) := by
  exact ⟨H1, H2, H3 D r1 r2 hD h1 h2⟩

end ECDLP.R356J0

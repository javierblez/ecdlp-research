import Mathlib

namespace R95_3_EC_EisensteinGCD

/-- Zero-norm characterization in `ℤ[ω]`: `a^2 - a*b + b^2 = 0 ↔ a = 0 ∧ b = 0`. -/
theorem eisenstein_norm_eq_zero_iff (a b : ℤ) :
    a ^ 2 - a * b + b ^ 2 = 0 ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro h
    have hb : b = 0 := by nlinarith [sq_nonneg (2 * a - b)]
    subst hb
    have ha : a = 0 := by nlinarith
    exact ⟨ha, rfl⟩
  · rintro ⟨rfl, rfl⟩
    ring

end R95_3_EC_EisensteinGCD

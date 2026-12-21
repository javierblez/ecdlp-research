import Mathlib

namespace R95_2_EisensteinIdeal

/-- Exact `ℤ[ω]` ideal-norm divisibility: `N(a, b) ∣ N((a + b*ω)(c + d*ω))`. -/
theorem eisenstein_norm_dvd_mul (a b c d : ℤ) :
    (a ^ 2 - a * b + b ^ 2) ∣
      ((a * c - b * d) ^ 2 - (a * c - b * d) * (a * d + b * c - b * d) + (a * d + b * c - b * d) ^ 2) := by
  refine ⟨c ^ 2 - c * d + d ^ 2, ?_⟩
  ring

/-- Unit coordinate bound in `ℤ[ω]`: if `a^2 - a*b + b^2 = 1`, then `a^2 ≤ 1 ∧ b^2 ≤ 1`
(forcing `(a, b)` into the 6-element unit group `G_6 = {±1, ±ω, ±(1+ω)}`). -/
theorem eisenstein_unit_coord_bound (a b : ℤ) (h : a ^ 2 - a * b + b ^ 2 = 1) :
    a ^ 2 ≤ 1 ∧ b ^ 2 ≤ 1 := by
  constructor
  · nlinarith [sq_nonneg (2 * b - a)]
  · nlinarith [sq_nonneg (2 * a - b)]

end R95_2_EisensteinIdeal

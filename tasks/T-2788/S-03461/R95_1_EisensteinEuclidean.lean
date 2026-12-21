import Mathlib

namespace R95_1_EisensteinEuclidean

/-- Exact norm-Euclidean rounding constant `3/4 < 1` for `ℤ[ω]`:
for any `u, v : ℚ` with `|u| ≤ 1/2` and `|v| ≤ 1/2`, `u^2 - u*v + v^2 ≤ 3/4`. -/
theorem eisenstein_norm_euclidean_bound (u v : ℚ)
    (hu : |u| ≤ 1 / 2) (hv : |v| ≤ 1 / 2) :
    u ^ 2 - u * v + v ^ 2 ≤ 3 / 4 := by
  have hu1 : -(1 / 2 : ℚ) ≤ u ∧ u ≤ 1 / 2 := abs_le.mp hu
  have hv1 : -(1 / 2 : ℚ) ≤ v ∧ v ≤ 1 / 2 := abs_le.mp hv
  have hu2 : u ^ 2 ≤ 1 / 4 := by nlinarith
  have hv2 : v ^ 2 ≤ 1 / 4 := by nlinarith
  have huv : -u * v ≤ 1 / 4 := by nlinarith
  linarith

/-- Strict contraction `3/4 < 1` guaranteeing termination of Euclidean division in `ℤ[ω]`. -/
theorem eisenstein_euclidean_strict_lt_one (u v : ℚ)
    (hu : |u| ≤ 1 / 2) (hv : |v| ≤ 1 / 2) :
    u ^ 2 - u * v + v ^ 2 < 1 := by
  have h := eisenstein_norm_euclidean_bound u v hu hv
  linarith

end R95_1_EisensteinEuclidean

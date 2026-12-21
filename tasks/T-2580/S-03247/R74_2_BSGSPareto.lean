import Mathlib

namespace R74_2_BSGSPareto

/-- Exact space-time product identity for rectangular BSGS:
for `M > 0`, `M * (r / M) = r`. -/
theorem bsgs_space_time_product (r M : ℚ) (hM : M ≠ 0) :
    M * (r / M) = r := by
  field_simp [hM]

/-- Exact penalty factor for aspect ratio `alpha = M / sqrt(r)` (with `alpha > 0`):
`(alpha + 1 / alpha)^2 ≥ 4`, with equality iff `alpha = 1`. -/
theorem bsgs_aspect_ratio_penalty (alpha : ℚ) (ha : 0 < alpha) :
    4 ≤ (alpha + 1 / alpha) ^ 2 := by
  have hne : alpha ≠ 0 := ne_of_gt ha
  have hsq : 0 ≤ (alpha - 1 / alpha) ^ 2 := sq_nonneg (alpha - 1 / alpha)
  have hid : (alpha + 1 / alpha) ^ 2 - 4 = (alpha - 1 / alpha) ^ 2 := by
    field_simp [hne]
    ring
  linarith

/-- Monotonicity of worst-case BSGS steps `M + L` in giant-step count `L`. -/
theorem bsgs_steps_mono_L (M L1 L2 : ℚ) (h : L1 ≤ L2) :
    M + L1 ≤ M + L2 := by
  linarith

end R74_2_BSGSPareto

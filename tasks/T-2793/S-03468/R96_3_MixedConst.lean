import Mathlib

namespace R96_3_MixedConst

/-- Constant-factor mixed-addition speedup preserves `Omega(sqrt(r))` ECDLP complexity:
if `0 < c_m`, `0 < α`, and `α * r ≤ T^2`, then `(c_m^2 * α) * r ≤ (c_m * T)^2`. -/
theorem mixed_add_preserves_sqrt_barrier (r : ℕ) (c_m α T : ℚ)
    (hc : 0 < c_m) (hα : 0 < α) (hbound : α * (r : ℚ) ≤ T ^ 2) :
    0 < c_m ^ 2 * α ∧ (c_m ^ 2 * α) * (r : ℚ) ≤ (c_m * T) ^ 2 := by
  have hc2 : 0 < c_m ^ 2 := sq_pos_of_pos hc
  refine ⟨mul_pos hc2 hα, ?_⟩
  have hmul := mul_le_mul_of_nonneg_left hbound (le_of_lt hc2)
  linarith

end R96_3_MixedConst

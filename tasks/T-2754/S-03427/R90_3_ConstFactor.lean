import Mathlib

namespace R90_3_ConstFactor

/-- Constant-factor field-arithmetic speedup preserves `Omega(sqrt(r))` complexity:
if `0 < c`, `0 < g_min`, and `g_min^2 ≥ α * r`, then total wall-clock work `W = c * g_min`
satisfies `W^2 ≥ (c^2 * α) * r` with `c^2 * α > 0`. -/
theorem const_factor_preserves_sqrt_barrier (r : ℕ) (c α g_min : ℚ)
    (hc : 0 < c) (hα : 0 < α) (hbound : α * (r : ℚ) ≤ g_min ^ 2) :
    0 < c ^ 2 * α ∧ (c ^ 2 * α) * (r : ℚ) ≤ (c * g_min) ^ 2 := by
  have hc2 : 0 < c ^ 2 := sq_pos_of_pos hc
  refine ⟨mul_pos hc2 hα, ?_⟩
  have hmul := mul_le_mul_of_nonneg_left hbound (le_of_lt hc2)
  linarith

end R90_3_ConstFactor

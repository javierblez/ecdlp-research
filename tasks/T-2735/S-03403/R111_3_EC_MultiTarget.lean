import Mathlib

namespace R111_3_EC_MultiTarget

/-- Multi-target collision extraction soundness over `ZMod r` (prime `r`):
if target `Q_j = x_j • P` collides with walk point `a • P + b • Q_j = c • P + d • Q_j`
with `b ≠ d`, then `x_j = (c - a) * (b - d)⁻¹`. -/
theorem multi_target_extract (r : ℕ) [Fact r.Prime] (a b c d x : ZMod r)
    (hcoll : a + b * x = c + d * x) (hne : b ≠ d) :
    x = (c - a) * (b - d)⁻¹ := by
  have hsub : (b - d) * x = c - a := by linear_combination hcoll
  have hnz : b - d ≠ 0 := sub_ne_zero.mpr hne
  calc x = (b - d)⁻¹ * ((b - d) * x) := by rw [← mul_assoc, inv_mul_cancel₀ hnz, one_mul]
    _ = (b - d)⁻¹ * (c - a) := by rw [hsub]
    _ = (c - a) * (b - d)⁻¹ := mul_comm _ _

/-- Target-index collision soundness for direct walk-to-target hit:
if `a + b * x_j = x_j` in `ZMod r` with `b ≠ 1`, then `x_j = a * (1 - b)⁻¹`. -/
theorem direct_target_hit_extract (r : ℕ) [Fact r.Prime] (a b x : ZMod r)
    (hcoll : a + b * x = x) (hne : b ≠ 1) :
    x = a * (1 - b)⁻¹ := by
  have hsub : (1 - b) * x = a := by linear_combination -hcoll
  have hnz : 1 - b ≠ 0 := sub_ne_zero.mpr hne.symm
  calc x = (1 - b)⁻¹ * ((1 - b) * x) := by rw [← mul_assoc, inv_mul_cancel₀ hnz, one_mul]
    _ = (1 - b)⁻¹ * a := by rw [hsub]
    _ = a * (1 - b)⁻¹ := mul_comm _ _

end R111_3_EC_MultiTarget

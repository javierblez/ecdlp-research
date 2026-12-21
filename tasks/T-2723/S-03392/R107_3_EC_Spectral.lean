import Mathlib

namespace R107_3_EC_Spectral

/-- Exact additive-walk collision extraction in a prime-order group `G` (represented over `ZMod r`):
if `a1 + b1 * x = a2 + b2 * x` in `ZMod r` (prime `r`) with `b1 ≠ b2`, then
`x = (a2 - a1) * (b1 - b2)⁻¹`. -/
theorem rho_collision_extract
    (r : ℕ) [Fact r.Prime] (a1 b1 a2 b2 x : ZMod r)
    (hcoll : a1 + b1 * x = a2 + b2 * x)
    (hne : b1 ≠ b2) :
    x = (a2 - a1) * (b1 - b2)⁻¹ := by
  have hsub : (b1 - b2) * x = a2 - a1 := by
    linear_combination hcoll
  have hnz : b1 - b2 ≠ 0 := sub_ne_zero.mpr hne
  calc x = (b1 - b2)⁻¹ * ((b1 - b2) * x) := by rw [← mul_assoc, inv_mul_cancel₀ hnz, one_mul]
    _ = (b1 - b2)⁻¹ * (a2 - a1) := by rw [hsub]
    _ = (a2 - a1) * (b1 - b2)⁻¹ := mul_comm _ _

/-- Calibration bound for Pollard-rho empirical work: if `0 < c` and `c * r ≤ E_emp ^ 2`
and `E_emp ≤ E_alg`, with `0 ≤ E_emp`, then `c * r ≤ E_alg ^ 2`. -/
theorem empirical_sqrt_lower_bound (r : ℕ) (c E_emp E_alg : ℚ)
    (hc : 0 < c) (hcal : c * (r : ℚ) ≤ E_emp ^ 2) (hnn : 0 ≤ E_emp) (hle : E_emp ≤ E_alg) :
    0 < c ∧ c * (r : ℚ) ≤ E_alg ^ 2 := by
  refine ⟨hc, le_trans hcal ?_⟩
  nlinarith

end R107_3_EC_Spectral

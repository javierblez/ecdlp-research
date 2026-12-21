import Mathlib

namespace Fp2Tower

/-- Norm of the quadratic extension `F_p[u]/(u^2+1)` represented by `a + b*u`. -/
def fp2_norm (a b : ℤ) : ℤ :=
  a^2 + b^2

/-- The norm-1 subgroup of the quadratic torus is closed under multiplication. -/
theorem fp2_norm_one_closed (a b c d : ℤ)
    (ha : fp2_norm a b = 1) (hc : fp2_norm c d = 1) :
    fp2_norm (a * c - b * d) (a * d + b * c) = 1 := by
  unfold fp2_norm at *
  have h : (a * c - b * d)^2 + (a * d + b * c)^2 =
      (a^2 + b^2) * (c^2 + d^2) := by
    ring
  rw [h, ha, hc]
  norm_num

end Fp2Tower

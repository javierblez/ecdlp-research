import Mathlib

namespace Fp2Tower

/-- Norm of the quadratic extension `F_p[u]/(u^2+1)` represented by `a + b*u`. -/
def fp2_norm (a b : ℤ) : ℤ :=
  a^2 + b^2

/-- Multiplication by the Frobenius conjugate `a - b*u` lands in the base field
with value `fp2_norm a b`. -/
theorem fp2_conj_mul_norm (a b : ℤ) :
    a * a - b * (-b) = fp2_norm a b ∧ a * (-b) + b * a = 0 := by
  constructor
  · unfold fp2_norm
    ring
  · ring

end Fp2Tower

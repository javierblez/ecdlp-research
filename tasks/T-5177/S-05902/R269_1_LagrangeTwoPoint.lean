import Mathlib.Tactic

namespace ECDLP.R269

/-- Shamir 2-of-n Lagrange interpolation in the exponent:
    `((x2 - x1) * s) • P = x2 • ((s + a * x1) • P) - x1 • ((s + a * x2) • P)`. -/
theorem lagrange_two_point_exp {G : Type*} [AddCommGroup G]
    (P : G) (s a x1 x2 : ℤ) :
    ((x2 - x1) * s) • P = x2 • ((s + a * x1) • P) - x1 • ((s + a * x2) • P) := by
  have h : (x2 - x1) * s = x2 * (s + a * x1) - x1 * (s + a * x2) := by ring
  rw [← mul_zsmul, ← mul_zsmul, h, sub_zsmul, sub_eq_add_neg]

end ECDLP.R269

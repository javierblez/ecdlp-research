import Mathlib.Tactic

namespace ECDLP.R306

/-- Exact 2-of-`t` Shamir Lagrange group-exponent reconstruction at `x = 0`. -/
theorem lagrange_2pt_recon {G : Type*} [AddCommGroup G]
    (G0 : G) (a0 a1 x1 x2 : ℤ) :
    ((x2 - x1) * a0) • G0 = x2 • ((a0 + a1 * x1) • G0) - x1 • ((a0 + a1 * x2) • G0) := by
  have h : (x2 - x1) * a0 = x2 * (a0 + a1 * x1) - x1 * (a0 + a1 * x2) := by ring
  rw [h, sub_zsmul, mul_zsmul, mul_zsmul, ← sub_eq_add_neg]

end ECDLP.R306

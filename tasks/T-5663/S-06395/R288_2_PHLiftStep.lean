import Mathlib.Tactic

namespace ECDLP.R288

/-- Pohlig-Hellman Hensel lift step: subtracting `k0 • P` projects `k1` into the order-`p` subgroup. -/
theorem ph_lift_step {G : Type*} [AddCommGroup G]
    (P Q : G) (k0 k1 k2 p r : ℤ)
    (hQ : Q = (k0 + p * k1 + p ^ 2 * k2) • P)
    (hord : (p ^ 2 * r) • P = 0) :
    r • (Q - k0 • P) = (r * p * k1) • P := by
  have hsub : Q - k0 • P = (p * k1 + p ^ 2 * k2) • P := by
    rw [hQ, add_zsmul, add_zsmul, add_zsmul]
    abel
  rw [hsub, add_zsmul, smul_add, ← mul_zsmul, ← mul_zsmul]
  have hzero : (r * (p ^ 2 * k2)) • P = 0 := by
    calc (r * (p ^ 2 * k2)) • P = (k2 * (p ^ 2 * r)) • P := by congr 1; ring
      _ = k2 • ((p ^ 2 * r) • P) := by rw [mul_zsmul]
      _ = k2 • (0 : G) := by rw [hord]
      _ = 0 := smul_zero k2
  rw [hzero, add_zero]
  congr 1; ring

end ECDLP.R288

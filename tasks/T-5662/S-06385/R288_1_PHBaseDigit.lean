import Mathlib.Tactic

namespace ECDLP.R288

/-- Pohlig-Hellman base-`p` digit projection: `(p*r) • P = 0` implies `r • ((k0 + p*k1) • P) = (r*k0) • P`. -/
theorem ph_base_digit {G : Type*} [AddCommGroup G]
    (P Q : G) (k0 k1 p r : ℤ)
    (hQ : Q = (k0 + p * k1) • P)
    (hord : (p * r) • P = 0) :
    r • Q = (r * k0) • P := by
  rw [hQ, add_zsmul, smul_add, ← mul_zsmul, ← mul_zsmul]
  have hzero : (r * (p * k1)) • P = 0 := by
    calc (r * (p * k1)) • P = (k1 * (p * r)) • P := by congr 1; ring
      _ = k1 • ((p * r) • P) := by rw [mul_zsmul]
      _ = k1 • (0 : G) := by rw [hord]
      _ = 0 := smul_zero k1
  rw [hzero, add_zero]

end ECDLP.R288

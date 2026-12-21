import Mathlib

/-- Multiplying by the cofactor kills a torsion summand of order dividing `h`. -/
theorem cofactor_clears_torsion {G : Type*} [AddCommGroup G]
    (P T : G) (h : ℤ) (hT : h • T = 0) :
    h • (P + T) = h • P := by
  rw [smul_add, hT, add_zero]

/-- Cofactor clearing preserves the discrete logarithm and removes injected torsion. -/
theorem cofactor_preserves_dlog {G : Type*} [AddCommGroup G]
    (P Q T : G) (h x : ℤ) (hT : h • T = 0) (hQ : Q = x • P + T) :
    h • Q = x • (h • P) := by
  rw [hQ, smul_add, hT, add_zero, ← mul_smul, mul_comm h x, mul_smul]

/-- A scalar clamped by the cofactor ignores the torsion summand. -/
theorem cofactor_scalar_clamp {G : Type*} [AddCommGroup G]
    (P T : G) (h s : ℤ) (hT : h • T = 0) :
    (h * s) • (P + T) = (h * s) • P := by
  have hkill : (h * s) • T = 0 := by
    rw [mul_comm h s, mul_smul, hT, smul_zero]
  rw [smul_add, hkill, add_zero]

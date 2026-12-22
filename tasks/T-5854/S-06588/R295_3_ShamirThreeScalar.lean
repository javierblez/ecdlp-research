import Mathlib.Tactic

namespace ECDLP.R295

/-- Simultaneous 3-scalar Straus/Shamir doubling step for batch ECDSA/Schnorr verification. -/
theorem shamir_three_scalar_step {G : Type*} [AddCommGroup G]
    (P Q R : G) (a b c da db dc : ℤ) :
    (2 * a + da) • P + (2 * b + db) • Q + (2 * c + dc) • R =
      (2 : ℤ) • (a • P + b • Q + c • R) + (da • P + db • Q + dc • R) := by
  rw [add_zsmul, add_zsmul, add_zsmul, smul_add, smul_add, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul]
  abel

end ECDLP.R295

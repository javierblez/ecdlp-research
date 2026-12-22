import Mathlib.Tactic

namespace ECDLP.R295

/-- Shamir's Trick / Straus simultaneous 2-scalar multiplication Horner doubling step. -/
theorem shamir_two_scalar_step {G : Type*} [AddCommGroup G]
    (P Q : G) (a b da db : ℤ) :
    (2 * a + da) • P + (2 * b + db) • Q = (2 : ℤ) • (a • P + b • Q) + (da • P + db • Q) := by
  rw [add_zsmul, add_zsmul, smul_add, ← mul_zsmul, ← mul_zsmul]
  abel

end ECDLP.R295

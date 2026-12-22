import Mathlib.Tactic

namespace ECDLP.R305

/-- Randomized 2-signature EdDSA batch verification completeness. -/
theorem eddsa_batch_verify {G : Type*} [AddCommGroup G]
    (B A1 A2 R1 R2 : G) (S1 S2 h1 h2 z1 z2 : ℤ)
    (h1eq : S1 • B = R1 + h1 • A1) (h2eq : S2 • B = R2 + h2 • A2) :
    (z1 * S1 + z2 * S2) • B = (z1 • R1 + z2 • R2) + ((z1 * h1) • A1 + (z2 * h2) • A2) := by
  rw [add_zsmul, mul_zsmul, mul_zsmul, h1eq, h2eq, smul_add, smul_add, ← mul_zsmul, ← mul_zsmul]
  abel

end ECDLP.R305

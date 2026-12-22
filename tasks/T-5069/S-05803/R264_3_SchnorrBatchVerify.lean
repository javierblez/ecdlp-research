import Mathlib.Tactic

namespace ECDLP.R264

/-- Randomized two-signature Schnorr batch verification completeness:
    valid signatures `s1 • P = R1 + e1 • Q1` and `s2 • P = R2 + e2 • Q2` satisfy
    `(a1 * s1 + a2 * s2) • P = (a1 • R1 + a2 • R2) + ((a1 * e1) • Q1 + (a2 * e2) • Q2)`. -/
theorem schnorr_batch_verify {G : Type*} [AddCommGroup G]
    (P R1 R2 Q1 Q2 : G) (a1 a2 e1 e2 s1 s2 : ℤ)
    (h1 : s1 • P = R1 + e1 • Q1)
    (h2 : s2 • P = R2 + e2 • Q2) :
    (a1 * s1 + a2 * s2) • P = (a1 • R1 + a2 • R2) + ((a1 * e1) • Q1 + (a2 * e2) • Q2) := by
  rw [add_zsmul, mul_zsmul, mul_zsmul, h1, h2, smul_add, smul_add, ← mul_zsmul, ← mul_zsmul]
  abel

end ECDLP.R264

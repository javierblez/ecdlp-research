import Mathlib.Tactic

namespace ECDLP.R296

/-- Randomized 3-signature BIP-340 Schnorr batch verification completeness over any `AddCommGroup`. -/
theorem schnorr_batch_three {G : Type*} [AddCommGroup G]
    (G0 R1 R2 R3 P1 P2 P3 : G) (s1 s2 s3 e1 e2 e3 a2 a3 : ℤ)
    (h1 : s1 • G0 = R1 + e1 • P1)
    (h2 : s2 • G0 = R2 + e2 • P2)
    (h3 : s3 • G0 = R3 + e3 • P3) :
    (s1 + a2 * s2 + a3 * s3) • G0 =
      (R1 + a2 • R2 + a3 • R3) + (e1 • P1 + (a2 * e2) • P2 + (a3 * e3) • P3) := by
  rw [add_zsmul, add_zsmul, mul_zsmul, mul_zsmul, h1, h2, h3, smul_add, smul_add, ← mul_zsmul, ← mul_zsmul]
  abel

end ECDLP.R296

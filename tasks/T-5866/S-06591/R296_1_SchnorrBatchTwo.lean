import Mathlib.Tactic

namespace ECDLP.R296

/-- Randomized 2-signature BIP-340 Schnorr batch verification completeness over any `AddCommGroup`. -/
theorem schnorr_batch_two {G : Type*} [AddCommGroup G]
    (G0 R1 R2 P1 P2 : G) (s1 s2 e1 e2 a : ℤ)
    (h1 : s1 • G0 = R1 + e1 • P1)
    (h2 : s2 • G0 = R2 + e2 • P2) :
    (s1 + a * s2) • G0 = (R1 + a • R2) + (e1 • P1 + (a * e2) • P2) := by
  rw [add_zsmul, mul_zsmul, h1, h2, smul_add, ← mul_zsmul]
  abel

end ECDLP.R296

import Mathlib

namespace T0104_R106_1

/-- Schnorr signature completeness in any `AddCommGroup`:
Given public key `Q = d • P`, commitment `R = k • P`, challenge `e`, and response `s = k + e * d`,
the verifier equation `s • P = R + e • Q` holds identically. -/
theorem schnorr_completeness {G : Type*} [AddCommGroup G] (P Q R : G) (k d e s : ℤ)
    (hQ : Q = d • P) (hR : R = k • P) (hs : s = k + e * d) :
    s • P = R + e • Q := by
  rw [hs, hR, hQ, add_zsmul, mul_zsmul]

/-- Batch-verification linear combination soundness for two Schnorr signatures:
if `s1 • P = R1 + e1 • Q1` and `s2 • P = R2 + e2 • Q2`, then for any random weight `a : ℤ`,
`(s1 + a * s2) • P = (R1 + a • R2) + (e1 • Q1 + (a * e2) • Q2)`. -/
theorem schnorr_batch_verify {G : Type*} [AddCommGroup G]
    (P Q1 Q2 R1 R2 : G) (e1 e2 s1 s2 a : ℤ)
    (h1 : s1 • P = R1 + e1 • Q1) (h2 : s2 • P = R2 + e2 • Q2) :
    (s1 + a * s2) • P = (R1 + a • R2) + (e1 • Q1 + (a * e2) • Q2) := by
  rw [add_zsmul, mul_zsmul, h1, h2, smul_add, mul_zsmul]
  abel

end T0104_R106_1

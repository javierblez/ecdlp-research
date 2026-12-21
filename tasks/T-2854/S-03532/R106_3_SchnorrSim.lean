import Mathlib

namespace T0104_R106_3

/-- Two-party MuSig-style Schnorr key-aggregation completeness in any `AddCommGroup`:
Given public keys `Q1 = d1 • P`, `Q2 = d2 • P`, commitments `R1 = k1 • P`, `R2 = k2 • P`,
weights `a1, a2`, aggregate key `Q = a1 • Q1 + a2 • Q2`, aggregate nonce `R = R1 + R2`,
and aggregate response `s = (k1 + k2) + e * (a1 * d1 + a2 * d2)`,
the aggregate verifier equation `s • P = R + e • Q` holds identically. -/
theorem schnorr_musig_completeness {G : Type*} [AddCommGroup G]
    (P Q1 Q2 R1 R2 : G) (d1 d2 k1 k2 a1 a2 e : ℤ)
    (hQ1 : Q1 = d1 • P) (hQ2 : Q2 = d2 • P)
    (hR1 : R1 = k1 • P) (hR2 : R2 = k2 • P) :
    ((k1 + k2) + e * (a1 * d1 + a2 * d2)) • P =
    (R1 + R2) + e • (a1 • Q1 + a2 • Q2) := by
  rw [hQ1, hQ2, hR1, hR2, smul_add, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul,
      ← add_zsmul, ← add_zsmul, ← add_zsmul]
  congr 1
  ring

end T0104_R106_3

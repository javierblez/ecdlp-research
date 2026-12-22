import Mathlib.Tactic

namespace ECDLP.R270

/-- MuSig2 key-aggregation + Taproot tweak linearity:
    if `Q1 = d1 • P` and `Q2 = d2 • P`, then
    `(a1 • Q1 + a2 • Q2) + t • P = (a1 * d1 + a2 * d2 + t) • P`. -/
theorem musig2_keyagg_tweak {G : Type*} [AddCommGroup G]
    (P Q1 Q2 : G) (d1 d2 a1 a2 t : ℤ)
    (hq1 : Q1 = d1 • P)
    (hq2 : Q2 = d2 • P) :
    (a1 • Q1 + a2 • Q2) + t • P = (a1 * d1 + a2 * d2 + t) • P := by
  rw [hq1, hq2, ← mul_zsmul, ← mul_zsmul, ← add_zsmul, ← add_zsmul]

end ECDLP.R270

import Mathlib.Tactic

namespace ECDLP.R283

/-- MuSig2 coefficient-weighted public-key aggregation `a1 • X1 + a2 • X2 = (a1*x1 + a2*x2) • P`. -/
theorem musig2_key_agg {G : Type*} [AddCommGroup G]
    (P X1 X2 : G) (x1 x2 a1 a2 : ℤ)
    (hX1 : X1 = x1 • P) (hX2 : X2 = x2 • P) :
    a1 • X1 + a2 • X2 = (a1 * x1 + a2 * x2) • P := by
  subst hX1 hX2
  rw [← mul_zsmul, ← mul_zsmul, ← add_zsmul]

end ECDLP.R283

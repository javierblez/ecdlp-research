import Mathlib.Tactic

namespace ECDLP.R283

/-- MuSig2 2-nonce aggregation `(R11 + R21) + b • (R12 + R22)`. -/
theorem musig2_nonce_agg {G : Type*} [AddCommGroup G]
    (P R11 R12 R21 R22 : G) (r11 r12 r21 r22 b : ℤ)
    (h11 : R11 = r11 • P) (h12 : R12 = r12 • P)
    (h21 : R21 = r21 • P) (h22 : R22 = r22 • P) :
    (R11 + R21) + b • (R12 + R22) = ((r11 + b * r12) + (r21 + b * r22)) • P := by
  subst h11 h12 h21 h22
  rw [smul_add, ← mul_zsmul, ← mul_zsmul]
  rw [← add_zsmul, ← add_zsmul, ← add_zsmul]
  congr 1; ring

end ECDLP.R283

import Mathlib.Tactic

namespace ECDLP.R283

/-- MuSig2 aggregate Schnorr signature verification equation. -/
theorem musig2_sign_verify {G : Type*} [AddCommGroup G]
    (P : G) (r11 r12 r21 r22 b c a1 a2 x1 x2 s1 s2 : ℤ)
    (hs1 : s1 = r11 + b * r12 + c * a1 * x1)
    (hs2 : s2 = r21 + b * r22 + c * a2 * x2) :
    (s1 + s2) • P = ((r11 + b * r12) + (r21 + b * r22)) • P + c • ((a1 * x1 + a2 * x2) • P) := by
  rw [hs1, hs2, ← mul_zsmul, ← add_zsmul]
  congr 1; ring

end ECDLP.R283

import Mathlib.Tactic

namespace ECDLP.R307

/-- Linkable Ring Signature (LSAG) key-image DLEQ verification completeness. -/
theorem linkable_key_image_dleq {G : Type*} [AddCommGroup G]
    (G0 H0 P I RG RH : G) (x k c s : ℤ)
    (hP : P = x • G0) (hI : I = x • H0)
    (hRG : RG = k • G0) (hRH : RH = k • H0) (hs : s = k + c * x) :
    (s • G0 = RG + c • P) ∧ (s • H0 = RH + c • I) := by
  subst hP hI hRG hRH hs
  constructor
  · rw [← mul_zsmul, ← add_zsmul]
  · rw [← mul_zsmul, ← add_zsmul]

end ECDLP.R307

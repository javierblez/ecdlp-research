import Mathlib.Tactic

namespace ECDLP.R302

/-- Blind Schnorr unblinded signature verification completeness `s • G0 = R' + c' • Y`. -/
theorem blind_schnorr_verify {G : Type*} [AddCommGroup G]
    (G0 Y R Rp : G) (x k a b c cp sp s : ℤ)
    (hY : Y = x • G0) (hR : R = k • G0) (hRp : Rp = R + a • G0 + b • Y)
    (hc : c = cp + b) (hsp : sp = k + c * x) (hs : s = sp + a) :
    s • G0 = Rp + cp • Y := by
  subst hY hR hRp hc hsp hs
  rw [← mul_zsmul, ← mul_zsmul, ← add_zsmul, ← add_zsmul, ← add_zsmul]
  congr 1; ring

end ECDLP.R302

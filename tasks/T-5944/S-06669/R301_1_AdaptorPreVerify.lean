import Mathlib.Tactic

namespace ECDLP.R301

/-- Scriptless-Script Adaptor Schnorr pre-signature verification and completion equation over any `AddCommGroup`. -/
theorem adaptor_pre_verify {G : Type*} [AddCommGroup G]
    (G0 Y R T : G) (x k t c sp : ℤ)
    (hY : Y = x • G0) (hR : R = k • G0) (hT : T = t • G0) (hsp : sp = k + c * x) :
    sp • G0 = R + c • Y ∧ (sp + t) • G0 = (R + T) + c • Y := by
  subst hY hR hT hsp
  constructor
  · rw [add_zsmul, ← mul_zsmul]
  · rw [add_zsmul, add_zsmul, ← mul_zsmul]; abel

end ECDLP.R301

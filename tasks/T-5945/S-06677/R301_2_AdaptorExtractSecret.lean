import Mathlib.Tactic

namespace ECDLP.R301

/-- Adaptor Schnorr atomic-swap witness extraction: `s - s'` recovers the discrete log of `T`. -/
theorem adaptor_extract_secret {G : Type*} [AddCommGroup G]
    (G0 Y R T : G) (sp s c : ℤ)
    (h1 : sp • G0 = R + c • Y)
    (h2 : s • G0 = (R + T) + c • Y) :
    (s - sp) • G0 = T := by
  rw [sub_zsmul, h2, h1]
  abel

end ECDLP.R301

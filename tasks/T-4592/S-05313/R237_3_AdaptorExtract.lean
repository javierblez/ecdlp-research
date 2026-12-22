import Mathlib.Tactic

namespace AdaptorExtractSecret

theorem adaptor_secret_extract {G : Type*} [AddCommGroup G]
    (s' s c : ℤ) (G0 R T P : G)
    (h1 : s' • G0 = (R + T) + c • P)
    (h2 : s • G0 = R + c • P) :
    (s' - s) • G0 = T := by
  rw [sub_zsmul, h1, h2]
  abel

end AdaptorExtractSecret

import Mathlib.Tactic

namespace AdaptorAdaptSig

theorem adaptor_reveal_valid {G : Type*} [AddCommGroup G]
    (s' t c : ℤ) (G0 R P : G)
    (h : s' • G0 = (R + t • G0) + c • P) :
    (s' - t) • G0 = R + c • P := by
  rw [sub_zsmul, h]
  abel

end AdaptorAdaptSig

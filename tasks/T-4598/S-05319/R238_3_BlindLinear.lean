import Mathlib.Tactic

namespace BlindSchnorrLinear

theorem blind_schnorr_unblind_linear {G : Type*} [AddCommGroup G]
    (s a b c' : ℤ) (G0 R P : G)
    (h : s • G0 = R + (c' + b) • P) :
    (s + a) • G0 = (R + a • G0 + b • P) + c' • P := by
  rw [add_zsmul, h, add_zsmul]
  abel

end BlindSchnorrLinear

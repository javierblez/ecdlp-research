import Mathlib.Tactic

namespace BlindSchnorrUnblind

theorem blind_schnorr_unblind_verify {G : Type*} [AddCommGroup G]
    (k c' b x a : ℤ) (G0 : G) :
    ((k + (c' + b) * x) + a) • G0 =
    (k • G0 + a • G0 + b • (x • G0)) + c' • (x • G0) := by
  rw [← mul_zsmul, ← mul_zsmul, ← add_zsmul, ← add_zsmul, ← add_zsmul]
  congr 1
  ring

end BlindSchnorrUnblind

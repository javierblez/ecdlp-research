import Mathlib.Tactic

namespace MuSigTwoPartySign

theorem musig_two_party_sign {G : Type*} [AddCommGroup G]
    (k1 k2 c a1 x1 a2 x2 : ℤ) (G0 : G) :
    (k1 + c * a1 * x1) • G0 + (k2 + c * a2 * x2) • G0 =
    (k1 + k2) • G0 + c • (a1 • (x1 • G0) + a2 • (x2 • G0)) := by
  have hL : (k1 + c * a1 * x1) • G0 + (k2 + c * a2 * x2) • G0 =
      ((k1 + c * a1 * x1) + (k2 + c * a2 * x2)) • G0 := by
    rw [← add_zsmul]
  have hR : (k1 + k2) • G0 + c • (a1 • (x1 • G0) + a2 • (x2 • G0)) =
      ((k1 + k2) + c * (a1 * x1 + a2 * x2)) • G0 := by
    rw [← mul_zsmul, ← mul_zsmul, ← add_zsmul, ← mul_zsmul, ← add_zsmul]
  rw [hL, hR]
  congr 1
  ring

end MuSigTwoPartySign

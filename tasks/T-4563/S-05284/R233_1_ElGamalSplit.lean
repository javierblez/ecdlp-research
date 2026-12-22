import Mathlib.Tactic

namespace ElGamalThreshShare

theorem elgamal_threshold_dh_split {G : Type*} [AddCommGroup G]
    (r x1 x2 : ℤ) (G0 : G) :
    r • (x1 • G0 + x2 • G0) = x1 • (r • G0) + x2 • (r • G0) := by
  rw [zsmul_add, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul]
  rw [mul_comm r x1, mul_comm r x2]

end ElGamalThreshShare

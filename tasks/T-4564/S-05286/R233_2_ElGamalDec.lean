import Mathlib.Tactic

namespace ElGamalThreshDec

theorem elgamal_threshold_decrypt {G : Type*} [AddCommGroup G]
    (r x1 x2 : ℤ) (G0 M : G) :
    (M + r • (x1 • G0 + x2 • G0)) - x1 • (r • G0) - x2 • (r • G0) = M := by
  have h : r • (x1 • G0 + x2 • G0) = x1 • (r • G0) + x2 • (r • G0) := by
    rw [zsmul_add, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul]
    rw [mul_comm r x1, mul_comm r x2]
  rw [h]
  abel

end ElGamalThreshDec

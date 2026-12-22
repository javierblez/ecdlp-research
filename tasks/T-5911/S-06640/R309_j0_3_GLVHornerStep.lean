import Mathlib.Tactic

namespace ECDLP.R309J0

/-- Simultaneous 2D GLV-Shamir doubling step halving doublings from 256 to 128 on `secp256k1`. -/
theorem j0_glv_horner_step {G : Type*} [AddCommGroup G]
    (P PhiP : G) (k1 k2 d1 d2 : ℤ) :
    (2 * k1 + d1) • P + (2 * k2 + d2) • PhiP =
      (2 : ℤ) • (k1 • P + k2 • PhiP) + (d1 • P + d2 • PhiP) := by
  rw [add_zsmul, add_zsmul, smul_add, ← mul_zsmul, ← mul_zsmul]
  abel

end ECDLP.R309J0

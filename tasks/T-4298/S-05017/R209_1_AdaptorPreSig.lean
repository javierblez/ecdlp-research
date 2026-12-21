import Mathlib.Algebra.Group.Defs
import Mathlib.Tactic.Abel

namespace R209_1

/-- Schnorr adaptor pre-signature verification identity:
    if R = k•G0, Y = sk•G0, and s_hat = k + c * sk, then s_hat•G0 = R + c•Y. -/
theorem adaptor_presig_verify {G : Type*} [AddCommGroup G] (G0 Y R : G) (k sk c s_hat : ℤ)
    (hR : R = k • G0) (hY : Y = sk • G0) (hs : s_hat = k + c * sk) :
    s_hat • G0 = R + c • Y := by
  rw [hs, add_zsmul, mul_zsmul, ← hR, ← hY]

end R209_1

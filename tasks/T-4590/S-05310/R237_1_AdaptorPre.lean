import Mathlib.Tactic

namespace AdaptorPreVerify

theorem adaptor_presig_verify {G : Type*} [AddCommGroup G]
    (k t c x : ℤ) (G0 : G) :
    (k + t + c * x) • G0 = (k • G0 + t • G0) + c • (x • G0) := by
  rw [add_zsmul, add_zsmul, mul_zsmul]

end AdaptorPreVerify

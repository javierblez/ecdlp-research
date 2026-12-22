import Mathlib.Tactic

namespace ECVRFBaseCheck

theorem ecvrf_base_check {G : Type*} [AddCommGroup G] (k c x : ℤ) (G0 : G) :
    (k + c * x) • G0 - c • (x • G0) = k • G0 := by
  rw [add_zsmul, mul_zsmul]
  abel

end ECVRFBaseCheck

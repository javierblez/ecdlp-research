import Mathlib.Tactic

namespace ECVRFHashCheck

theorem ecvrf_hash_check {G : Type*} [AddCommGroup G] (k c x : ℤ) (H0 : G) :
    (k + c * x) • H0 - c • (x • H0) = k • H0 := by
  rw [add_zsmul, mul_zsmul]
  abel

end ECVRFHashCheck

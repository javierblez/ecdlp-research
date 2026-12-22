import Mathlib.Tactic

namespace VOPRFDLEQ

theorem voprf_dleq_verify {G : Type*} [AddCommGroup G]
    (kn c k r : ℤ) (H0 : G) :
    (kn - c * k) • (r • H0) + c • (k • (r • H0)) = kn • (r • H0) := by
  rw [← mul_zsmul, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul, ← add_zsmul]
  congr 1
  ring

end VOPRFDLEQ

import Mathlib.Tactic

namespace OPRFUnblindCancel

theorem oprf_unblind_cancel {G : Type*} [AddCommGroup G]
    (r r_inv k : ℤ) (H0 : G) (hinv : r_inv * r = 1) :
    r_inv • (k • (r • H0)) = k • H0 := by
  rw [← mul_zsmul, ← mul_zsmul]
  congr 1
  linear_combination k * hinv

end OPRFUnblindCancel

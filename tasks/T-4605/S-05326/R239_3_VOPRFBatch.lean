import Mathlib.Tactic

namespace VOPRFBatchLinear

theorem voprf_batch_linear {G : Type*} [AddCommGroup G]
    (k a b : ℤ) (H1 H2 : G) :
    k • (a • H1 + b • H2) = a • (k • H1) + b • (k • H2) := by
  rw [zsmul_add, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul]
  rw [mul_comm k a, mul_comm k b]

end VOPRFBatchLinear

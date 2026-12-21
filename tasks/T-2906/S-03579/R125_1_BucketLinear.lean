import Mathlib

namespace T0001_R125_1

/-- Pippenger multi-scalar bucket decomposition linearity in any `AddCommGroup`:
splitting each scalar modulo window radix `B` factors the high-window sum through a single `B • (...)`. -/
theorem pippenger_bucket_combine {G : Type*} [AddCommGroup G] (P1 P2 : G) (B k1 k2 r1 r2 : ℤ) :
    (k1 * B + r1) • P1 + (k2 * B + r2) • P2 =
    B • (k1 • P1 + k2 • P2) + (r1 • P1 + r2 • P2) := by
  rw [smul_add, ← mul_zsmul, ← mul_zsmul, add_zsmul, add_zsmul, mul_comm B k1, mul_comm B k2]
  abel

end T0001_R125_1

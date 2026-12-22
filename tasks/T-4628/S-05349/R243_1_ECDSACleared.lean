import Mathlib.Tactic

namespace ECDSAClearedEq

theorem ecdsa_cleared_verify {G : Type*} [AddCommGroup G]
    (s k z r d : ℤ) (G0 : G) (hs : s * k = z + r * d) :
    s • (k • G0) = z • G0 + r • (d • G0) := by
  rw [← mul_zsmul, hs, add_zsmul, mul_zsmul]

end ECDSAClearedEq

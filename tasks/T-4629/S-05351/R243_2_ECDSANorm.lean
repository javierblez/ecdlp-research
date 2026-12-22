import Mathlib.Tactic

namespace ECDSANormVerify

theorem ecdsa_norm_verify {G : Type*} [AddCommGroup G]
    (s s_inv k z r d : ℤ) (G0 : G)
    (hinv : s_inv * s = 1) (hs : s * k = z + r * d) :
    (z * s_inv) • G0 + (r * s_inv) • (d • G0) = k • G0 := by
  rw [← mul_zsmul, ← add_zsmul]
  congr 1
  linear_combination -s_inv * hs + k * hinv

end ECDSANormVerify

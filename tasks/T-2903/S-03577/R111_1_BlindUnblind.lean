import Mathlib

namespace T0104_R111_1

/-- Blind Schnorr signature unblinding correctness in any `AddCommGroup`:
blinding commitment `R' = R + a • P + b • Q`, challenge `e = e' - b` (`e' = e + b`),
and unblinding response `s' = s + a` yields a valid Schnorr signature `s' • P = R' + e' • Q`. -/
theorem blind_schnorr_unblind_verify {G : Type*} [AddCommGroup G]
    (P Q R R' : G) (d k a b e e' s s' : ℤ)
    (hQ : Q = d • P) (hR : R = k • P) (hR' : R' = R + a • P + b • Q)
    (he : e = e' + b) (hs : s = k + e * d) (hs' : s' = s + a) :
    s' • P = R' + e' • Q := by
  rw [hs', hs, he, hR', hR, hQ, add_mul, add_zsmul, add_zsmul, add_zsmul, mul_zsmul, mul_zsmul]
  abel

end T0104_R111_1

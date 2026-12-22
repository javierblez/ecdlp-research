import Mathlib.Tactic

namespace ECDLP.R277

/-- Blind Schnorr signature blinding/unblinding completeness:
    with `R' = R + a•P + b•Q`, `c = c' + b`, `s = k + c*d`, `s' = s + a`,
    the unblinded signature `(R', s')` verifies `s' • P = R' + c' • Q`. -/
theorem blind_schnorr_verify {G : Type*} [AddCommGroup G]
    (P Q R R' : G) (d k a b c c' s s' : ℤ)
    (hQ : Q = d • P) (hR : R = k • P) (hRp : R' = R + a • P + b • Q)
    (hc : c = c' + b) (hs : s = k + c * d) (hsp : s' = s + a) :
    s' • P = R' + c' • Q := by
  rw [hsp, hs, hc, hRp, hR, hQ, add_zsmul, add_zsmul, add_mul, add_zsmul, mul_zsmul, mul_zsmul]
  abel

end ECDLP.R277

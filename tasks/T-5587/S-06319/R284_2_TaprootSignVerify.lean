import Mathlib.Tactic

namespace ECDLP.R284

/-- BIP-341 Taproot tweaked-key Schnorr verification `s • G0 = R + e • Q`. -/
theorem taproot_sign_verify {G : Type*} [AddCommGroup G]
    (P Q R G0 : G) (d t k e s : ℤ)
    (hP : P = d • G0) (hQ : Q = P + t • G0) (hR : R = k • G0)
    (hs : s = k + e * (d + t)) :
    s • G0 = R + e • Q := by
  rw [hQ, hP, hR, hs, ← add_zsmul, ← mul_zsmul, ← add_zsmul]

end ECDLP.R284

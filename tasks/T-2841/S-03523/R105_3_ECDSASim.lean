import Mathlib

namespace T0104_R105_3

/-- ECDSA verification consistency in any `AddCommGroup` with public key `Q = d • G`:
if `s * k = z + r * d` (mod `n`), then `s • (k • G) = z • G + r • Q`. -/
theorem ecdsa_verify_consistency {G : Type*} [AddCommGroup G] (P Q : G) (k d r z s : ℤ)
    (hQ : Q = d • P) (hsig : s * k = z + r * d) :
    s • (k • P) = z • P + r • Q := by
  rw [hQ, ← mul_zsmul, ← mul_zsmul, hsig, add_zsmul]

end T0104_R105_3

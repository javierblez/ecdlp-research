import Mathlib

namespace T0104_R113_2

/-- BIP-341 Taproot key-path Schnorr spend verification in any `AddCommGroup`:
signing with tweaked private key `d + t` satisfies `s • G = R + e • (P + t • G)`
without revealing the committed script tree. -/
theorem taproot_tweaked_schnorr {G : Type*} [AddCommGroup G] (G_base P R : G) (d t k e s : ℤ)
    (hP : P = d • G_base) (hR : R = k • G_base) (hs : s = k + e * (d + t)) :
    s • G_base = R + e • (P + t • G_base) := by
  rw [hs, hR, hP, mul_add, smul_add, add_zsmul, add_zsmul, mul_zsmul, mul_zsmul]

end T0104_R113_2

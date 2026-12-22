import Mathlib.Tactic

namespace SigncryptionECKey

theorem signcryption_ephemeral_recover {G : Type*} [AddCommGroup G]
    (r dA s x : ℤ) (G0 : G) (hs : s * (r + dA) = x) :
    s • (r • G0 + dA • G0) = x • G0 := by
  rw [← add_zsmul, ← mul_zsmul, hs]

end SigncryptionECKey

import Mathlib.Tactic

namespace SigncryptionECRecip

theorem signcryption_recip_ecdh {G : Type*} [AddCommGroup G]
    (r dA dB s x : ℤ) (G0 : G) (hs : s * (r + dA) = x) :
    dB • (s • (r • G0 + dA • G0)) = x • (dB • G0) := by
  rw [← add_zsmul, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul]
  congr 1
  linear_combination dB * hs

end SigncryptionECRecip

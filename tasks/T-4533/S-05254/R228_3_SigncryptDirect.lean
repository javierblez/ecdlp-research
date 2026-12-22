import Mathlib.Tactic

namespace SigncryptionECDirect

theorem signcryption_direct_scalar {G : Type*} [AddCommGroup G]
    (r dA dB s x m : ℤ) (G0 : G) (hs : s * (r + dA) = x + m * 0) :
    (dB * s) • (r • G0 + dA • G0) = (x * dB) • G0 := by
  rw [← add_zsmul, ← mul_zsmul]
  congr 1
  linear_combination dB * hs

end SigncryptionECDirect

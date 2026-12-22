import Mathlib.Tactic

namespace ECDLP.R285

/-- Stealth-address ECDH shared secret commutativity `r • A = a • R`. -/
theorem stealth_ecdh_shared {G : Type*} [AddCommGroup G]
    (G0 A R : G) (a r : ℤ)
    (hA : A = a • G0) (hR : R = r • G0) :
    r • A = a • R := by
  rw [hA, hR, ← mul_zsmul, ← mul_zsmul, mul_comm]

end ECDLP.R285

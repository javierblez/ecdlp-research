import Mathlib.Tactic

namespace ECDLP.R265

/-- Radix/comb scalar splitting:
    if `k = klo + B * khi`, then `k • P = klo • P + khi • (B • P)`. -/
theorem comb_radix_split {G : Type*} [AddCommGroup G]
    (P : G) (k klo khi B : ℤ)
    (hk : k = klo + B * khi) :
    k • P = klo • P + khi • (B • P) := by
  rw [hk, add_zsmul, mul_comm B khi, mul_zsmul]

end ECDLP.R265

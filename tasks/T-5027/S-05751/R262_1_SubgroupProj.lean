import Mathlib.Tactic

namespace ECDLP.R262

/-- Pohlig-Hellman subgroup projection:
    if `Q = k • P`, `k = q * r + kr`, and `(m * r) • P = 0`, then `m • Q = kr • (m • P)`. -/
theorem pohlig_subgroup_proj {G : Type*} [AddCommGroup G]
    (P Q : G) (k m r q kr : ℤ)
    (hQ : Q = k • P)
    (hk : k = q * r + kr)
    (hord : (m * r) • P = 0) :
    m • Q = kr • (m • P) := by
  rw [hQ, hk, add_zsmul, smul_add]
  have hzero : m • ((q * r) • P) = 0 := by
    rw [← mul_zsmul]
    have hmul : m * (q * r) = q * (m * r) := by ring
    rw [hmul, mul_zsmul, hord, smul_zero]
  rw [hzero, zero_add, ← mul_zsmul, ← mul_zsmul, mul_comm]

end ECDLP.R262

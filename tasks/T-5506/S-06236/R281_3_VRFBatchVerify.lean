import Mathlib.Tactic

namespace ECDLP.R281

/-- Randomized batch verification of two EC-VRF DLEQ proofs with weight `a`. -/
theorem vrf_dleq_batch {G : Type*} [AddCommGroup G]
    (P H Y Gam U1 U2 V1 V2 : G) (s1 s2 c1 c2 a : ℤ)
    (h1 : s1 • P + c1 • Y = U1) (h2 : s2 • P + c2 • Y = U2)
    (h3 : s1 • H + c1 • Gam = V1) (h4 : s2 • H + c2 • Gam = V2) :
    (s1 + a * s2) • P + (c1 + a * c2) • Y = U1 + a • U2 ∧
    (s1 + a * s2) • H + (c1 + a * c2) • Gam = V1 + a • V2 := by
  constructor
  · rw [← h1, ← h2, smul_add, add_zsmul, add_zsmul, mul_zsmul, mul_zsmul]
    abel
  · rw [← h3, ← h4, smul_add, add_zsmul, add_zsmul, mul_zsmul, mul_zsmul]
    abel

end ECDLP.R281

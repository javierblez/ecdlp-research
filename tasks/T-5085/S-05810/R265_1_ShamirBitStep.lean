import Mathlib.Tactic

namespace ECDLP.R265

/-- Straus-Shamir simultaneous two-scalar multiplication recurrence:
    if `k1 = 2 * q1 + b1` and `k2 = 2 * q2 + b2`, then
    `k1 • P + k2 • Q = 2 • (q1 • P + q2 • Q) + (b1 • P + b2 • Q)`. -/
theorem shamir_bit_step {G : Type*} [AddCommGroup G]
    (P Q : G) (k1 k2 q1 q2 b1 b2 : ℤ)
    (h1 : k1 = 2 * q1 + b1)
    (h2 : k2 = 2 * q2 + b2) :
    k1 • P + k2 • Q = (2 : ℤ) • (q1 • P + q2 • Q) + (b1 • P + b2 • Q) := by
  rw [h1, h2, add_zsmul, add_zsmul, mul_zsmul, mul_zsmul, smul_add]
  abel

end ECDLP.R265

import Mathlib

namespace T0001_R126_3

/-- Three-signature randomized batch verification completeness in any `AddCommGroup`:
combining three valid equations `u_i • P + v_i • Q_i = R_i` with weights `1, w2, w3`
collapses all three generator multiplications into a single `(u1 + w2*u2 + w3*u3) • P`. -/
theorem batch_verify_three_sigs {G : Type*} [AddCommGroup G]
    (P Q1 Q2 Q3 R1 R2 R3 : G) (u1 u2 u3 v1 v2 v3 w2 w3 : ℤ)
    (h1 : u1 • P + v1 • Q1 = R1)
    (h2 : u2 • P + v2 • Q2 = R2)
    (h3 : u3 • P + v3 • Q3 = R3) :
    (u1 + w2 * u2 + w3 * u3) • P + v1 • Q1 + (w2 * v2) • Q2 + (w3 * v3) • Q3 =
    R1 + w2 • R2 + w3 • R3 := by
  rw [← h1, ← h2, ← h3, smul_add, smul_add, add_zsmul, add_zsmul,
      mul_zsmul, mul_zsmul, mul_zsmul, mul_zsmul]
  abel

end T0001_R126_3

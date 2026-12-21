import Mathlib

namespace T0001_R126_1

/-- Randomized batch ECDSA/Schnorr linear-combination completeness in any `AddCommGroup`:
combining two valid verification equations with random weight `w` collapses the two base-point
multiplications `u1 • P` and `u2 • P` into a single `(u1 + w * u2) • P`. -/
theorem batch_verify_completeness {G : Type*} [AddCommGroup G]
    (P Q1 Q2 R1 R2 : G) (u1 u2 v1 v2 w : ℤ)
    (h1 : u1 • P + v1 • Q1 = R1) (h2 : u2 • P + v2 • Q2 = R2) :
    (u1 + w * u2) • P + v1 • Q1 + (w * v2) • Q2 = R1 + w • R2 := by
  rw [← h1, ← h2, smul_add, add_zsmul, mul_zsmul, mul_zsmul]
  abel

end T0001_R126_1

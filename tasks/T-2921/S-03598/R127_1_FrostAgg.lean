import Mathlib

namespace T0001_R127_1

/-- FROST 2-of-n threshold Schnorr partial-signature aggregation in any `AddCommGroup`:
summing two valid Lagrange-weighted partial signatures `(z1, z2)` produces a valid standard
Schnorr signature against the aggregate public key `Y = L1 • Y1 + L2 • Y2`. -/
theorem frost_partial_sig_agg {G : Type*} [AddCommGroup G]
    (P R1 R2 Y1 Y2 : G) (z1 z2 e L1 L2 : ℤ)
    (h1 : z1 • P = R1 + (e * L1) • Y1) (h2 : z2 • P = R2 + (e * L2) • Y2) :
    (z1 + z2) • P = (R1 + R2) + e • (L1 • Y1 + L2 • Y2) := by
  rw [add_zsmul, h1, h2, smul_add, mul_zsmul, mul_zsmul]
  abel

end T0001_R127_1

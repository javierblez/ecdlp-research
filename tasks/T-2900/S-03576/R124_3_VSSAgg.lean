import Mathlib

namespace T0001_R124_3

/-- Feldman VSS commitment aggregation (Distributed Key Generation / DKG):
if dealer 1 commits to `(a0 + a1 * x)` and dealer 2 commits to `(b0 + b1 * x)`,
the combined share `(a0 + b0) + (a1 + b1) * x` verifies against the summed commitments
`(a0 • P + b0 • P) + x • (a1 • P + b1 • P)` in any `AddCommGroup`. -/
theorem feldman_dkg_aggregation {G : Type*} [AddCommGroup G]
    (P : G) (a0 a1 b0 b1 x : ℤ) :
    ((a0 + b0) + (a1 + b1) * x) • P =
    (a0 • P + b0 • P) + x • (a1 • P + b1 • P) := by
  rw [add_mul, smul_add, ← mul_zsmul, ← mul_zsmul, add_zsmul, add_zsmul, add_zsmul,
      mul_comm x a1, mul_comm x b1]

end T0001_R124_3

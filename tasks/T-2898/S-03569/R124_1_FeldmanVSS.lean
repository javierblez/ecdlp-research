import Mathlib

namespace T0001_R124_1

/-- Feldman VSS degree-1 share verification identity in any `AddCommGroup`:
a share `s = a0 + a1 * x` verifies against public commitments `(C0, C1) = (a0 • P, a1 • P)`. -/
theorem feldman_vss_linear_verify {G : Type*} [AddCommGroup G] (P : G) (a0 a1 x : ℤ) :
    (a0 + a1 * x) • P = a0 • P + x • (a1 • P) := by
  rw [add_zsmul, ← mul_zsmul, mul_comm x a1]

/-- Feldman VSS degree-2 (3-of-n threshold) share verification identity in any `AddCommGroup`:
`(a0 + a1 * x + a2 * x^2) • P = a0 • P + x • (a1 • P) + (x^2) • (a2 • P)`. -/
theorem feldman_vss_quad_verify {G : Type*} [AddCommGroup G] (P : G) (a0 a1 a2 x : ℤ) :
    (a0 + a1 * x + a2 * x ^ 2) • P = a0 • P + x • (a1 • P) + (x ^ 2) • (a2 • P) := by
  rw [add_zsmul, add_zsmul, ← mul_zsmul, ← mul_zsmul, mul_comm x a1, mul_comm (x ^ 2) a2]

end T0001_R124_1

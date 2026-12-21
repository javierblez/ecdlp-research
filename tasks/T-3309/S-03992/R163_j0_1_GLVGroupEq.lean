import Mathlib.Algebra.Group.Basic

/-!
# R163_j0.1: 2D GLV Endomorphism Group Scalar-Multiplication Reduction
In any `AddCommGroup G`, if `phiP = lam • P`, `n • P = 0`, and
`k1 + k2 * lam = k + m * n`, then `k1 • P + k2 • phiP = k • P`.
-/

theorem glv_group_scalar_mul_eq {G : Type*} [AddCommGroup G] (P phiP : G) (k k1 k2 lam m n : ℤ)
    (hphi : phiP = lam • P) (hord : n • P = 0) (hcong : k1 + k2 * lam = k + m * n) :
    k1 • P + k2 • phiP = k • P := by
  calc k1 • P + k2 • phiP = k1 • P + k2 • (lam • P) := by rw [hphi]
    _ = k1 • P + (k2 * lam) • P := by rw [← mul_zsmul]
    _ = (k1 + k2 * lam) • P := (add_zsmul P k1 (k2 * lam)).symm
    _ = (k + m * n) • P := by rw [hcong]
    _ = k • P + (m * n) • P := add_zsmul P k (m * n)
    _ = k • P + m • (n • P) := by rw [mul_zsmul]
    _ = k • P + m • 0 := by rw [hord]
    _ = k • P := by rw [zsmul_zero, add_zero]

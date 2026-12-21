import Mathlib.Algebra.Group.Basic

/-!
# R180.1: Pohlig-Hellman Cofactor Subgroup Projection
Proves in any `AddCommGroup G` that if `Q = k • P` and `n = q * r`, then
`r • Q = k • (r • P)` and `q • (r • P) = n • P`.
-/

theorem pohlig_hellman_subgroup_proj {G : Type*} [AddCommGroup G]
    (P Q : G) (k n q r : ℤ) (hQ : Q = k • P) (hn : n = q * r) :
    (r • Q = k • (r • P)) ∧ (q • (r • P) = n • P) := by
  constructor
  · rw [hQ, ← mul_zsmul, ← mul_zsmul, Int.mul_comm]
  · rw [hn, mul_zsmul]

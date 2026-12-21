import Mathlib.Algebra.Group.Defs
import Mathlib.Tactic.Abel

/-!
# R156_j0.2: G_6-Quotient Pollard-Rho Collision Extraction
In any `AddCommGroup G`, if `a1 • P + b1 • Q = lam • (a2 • P + b2 • Q)`, then
`(a1 - lam * a2) • P + (b1 - lam * b2) • Q = 0`.
-/

theorem g6_quotient_rho_collision {G : Type*} [AddCommGroup G] (P Q : G)
    (a1 b1 a2 b2 lam : ℤ)
    (hcol : a1 • P + b1 • Q = lam • (a2 • P + b2 • Q)) :
    (a1 - lam * a2) • P + (b1 - lam * b2) • Q = 0 := by
  have h0 : (a1 • P + b1 • Q) - lam • (a2 • P + b2 • Q) = 0 := sub_eq_zero.mpr hcol
  rw [zsmul_add, ← mul_zsmul, ← mul_zsmul] at h0
  rw [sub_zsmul, sub_zsmul, ← h0]
  abel

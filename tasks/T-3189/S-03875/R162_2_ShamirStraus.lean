import Mathlib.Algebra.Group.Defs
import Mathlib.Tactic.Abel

/-!
# R162.2: Shamir-Straus Simultaneous Multi-Scalar Doubling Step
In any `AddCommGroup G`,
`2 • (a • P + b • Q) + (c • P + d • Q) = (2 * a + c) • P + (2 * b + d) • Q`.
-/

theorem shamir_straus_double_step {G : Type*} [AddCommGroup G] (P Q : G) (a b c d : ℤ) :
    (2 : ℤ) • (a • P + b • Q) + (c • P + d • Q) =
    (2 * a + c) • P + (2 * b + d) • Q := by
  rw [zsmul_add, add_zsmul, add_zsmul, mul_zsmul, mul_zsmul]
  abel

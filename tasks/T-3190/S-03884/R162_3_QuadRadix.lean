import Mathlib.Algebra.Group.Defs
import Mathlib.Tactic.Abel

/-!
# R162.3: Quad-Radix Precomputed Table Evaluation Identity
In any `AddCommGroup G`,
`(k0 + k1*B + k2*B^2 + k3*B^3) • P = k0 • P + k1 • (B • P) + k2 • (B^2 • P) + k3 • (B^3 • P)`.
-/

theorem quad_radix_table_eval {G : Type*} [AddCommGroup G] (P : G) (k0 k1 k2 k3 B : ℤ) :
    (k0 + k1 * B + k2 * B ^ 2 + k3 * B ^ 3) • P =
    k0 • P + k1 • (B • P) + k2 • (B ^ 2 • P) + k3 • (B ^ 3 • P) := by
  rw [add_zsmul, add_zsmul, add_zsmul, mul_zsmul, mul_zsmul, mul_zsmul]

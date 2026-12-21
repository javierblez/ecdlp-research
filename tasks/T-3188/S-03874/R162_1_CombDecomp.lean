import Mathlib.Algebra.Group.Defs
import Mathlib.Tactic.Abel

/-!
# R162.1: 3-Window Fixed-Base Comb Scalar Decomposition
In any `AddCommGroup G`,
`(k0 + k1 * B + k2 * B^2) • P = k0 • P + k1 • (B • P) + k2 • (B^2 • P)`.
-/

theorem comb_three_window_decomp {G : Type*} [AddCommGroup G] (P : G) (k0 k1 k2 B : ℤ) :
    (k0 + k1 * B + k2 * B ^ 2) • P =
    k0 • P + k1 • (B • P) + k2 • (B ^ 2 • P) := by
  rw [add_zsmul, add_zsmul, mul_zsmul, mul_zsmul]

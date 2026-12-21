import Mathlib.Algebra.Group.Defs
import Mathlib.Tactic.Abel

/-!
# R176.3: Randomized Batch Schnorr Verification Linear Combination
In any `AddCommGroup G`, if `s1 • G0 = R1 + e1 • X1` and `s2 • G0 = R2 + e2 • X2`,
then `(s1 + a * s2) • G0 = (R1 + a • R2) + (e1 • X1 + (a * e2) • X2)`.
-/

theorem batch_schnorr_linear_comb {G : Type*} [AddCommGroup G]
    (G0 R1 R2 X1 X2 : G) (s1 s2 e1 e2 a : ℤ)
    (h1 : s1 • G0 = R1 + e1 • X1) (h2 : s2 • G0 = R2 + e2 • X2) :
    (s1 + a * s2) • G0 = (R1 + a • R2) + (e1 • X1 + (a * e2) • X2) := by
  rw [add_zsmul, mul_zsmul, h1, h2, zsmul_add, ← mul_zsmul]
  abel

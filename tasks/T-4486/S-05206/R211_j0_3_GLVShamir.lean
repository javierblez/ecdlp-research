import Mathlib.Algebra.Group.Defs
import Mathlib.Tactic.Abel

namespace R211_j0_3

/-- Shamir simultaneous doubling for GLV 2D scalar multiplication over any AddCommGroup. -/
theorem glv_shamir_dbl {G : Type*} [AddCommGroup G] (G0 : G) (lam a b : ℤ) :
    (2 : ℤ) • (a • G0 + b • (lam • G0)) = (2 * a) • G0 + (2 * b) • (lam • G0) := by
  simp only [zsmul_add, ← mul_zsmul, mul_assoc]

end R211_j0_3

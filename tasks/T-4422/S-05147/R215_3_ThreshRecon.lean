import Mathlib.Algebra.Group.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

namespace R215_3

/-- Exponentiated 2-of-n threshold public-key reconstruction over any AddCommGroup:
    (x2 - x1) • (a0 • G0) = x2 • ((a0 + a1*x1) • G0) - x1 • ((a0 + a1*x2) • G0). -/
theorem threshold_lagrange_group {G : Type*} [AddCommGroup G] (G0 : G) (a0 a1 x1 x2 : ℤ) :
    (x2 - x1) • (a0 • G0) = x2 • ((a0 + a1 * x1) • G0) - x1 • ((a0 + a1 * x2) • G0) := by
  have hk : (x2 - x1) * a0 = x2 * (a0 + a1 * x1) - x1 * (a0 + a1 * x2) := by ring
  rw [← mul_zsmul, ← mul_zsmul, ← mul_zsmul, hk, sub_zsmul]
  abel

end R215_3

import Mathlib.Algebra.Group.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

namespace R216_1

/-- Additive CDH random self-reducibility identity over any AddCommGroup:
    ((a + r1) * (b + r2)) • G0 = (a * b)•G0 + r2•(a•G0) + r1•(b•G0) + (r1 * r2)•G0. -/
theorem cdh_additive_self_red {G : Type*} [AddCommGroup G] (G0 : G) (a b r1 r2 : ℤ) :
    ((a + r1) * (b + r2)) • G0 =
    (a * b) • G0 + r2 • (a • G0) + r1 • (b • G0) + (r1 * r2) • G0 := by
  have h : (a + r1) * (b + r2) = a * b + r2 * a + r1 * b + r1 * r2 := by ring
  rw [h]
  simp only [add_zsmul, mul_zsmul]

end R216_1

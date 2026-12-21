import Mathlib.Algebra.Group.Defs
import Mathlib.Tactic.Abel

namespace R196_1

/-- Pollard's rho collision relation: a1•G + b1•Q = a2•G + b2•Q implies (a1 - a2)•G = (b2 - b1)•Q. -/
theorem pollard_rho_collision_eq {G : Type*} [AddCommGroup G] (G0 Q : G) (a1 b1 a2 b2 : ℤ)
    (hcoll : a1 • G0 + b1 • Q = a2 • G0 + b2 • Q) :
    (a1 - a2) • G0 = (b2 - b1) • Q := by
  have h : (a1 • G0 + b1 • Q) - (a2 • G0 + b2 • Q) = 0 := sub_eq_zero.mpr hcoll
  apply sub_eq_zero.mp
  rw [sub_zsmul, sub_zsmul, ← h]
  abel

end R196_1

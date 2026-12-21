import Mathlib.Algebra.Group.Defs
import Mathlib.Tactic.Abel

namespace R211_2

/-- Colliding two-base representations yield an ECDLP relation between G1 and G2:
    x1•G1 + x2•G2 = x1'•G1 + x2'•G2 -> (x1 - x1')•G1 = (x2' - x2)•G2. -/
theorem okamoto_collision_ecdlp {G : Type*} [AddCommGroup G] (G1 G2 : G) (x1 x2 x1' x2' : ℤ)
    (hcoll : x1 • G1 + x2 • G2 = x1' • G1 + x2' • G2) :
    (x1 - x1') • G1 = (x2' - x2) • G2 := by
  have h := sub_eq_zero.mpr hcoll
  apply sub_eq_zero.mp
  rw [sub_zsmul, sub_zsmul, ← h]
  abel

end R211_2

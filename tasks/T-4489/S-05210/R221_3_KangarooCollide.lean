import Mathlib.Algebra.Group.Defs
import Mathlib.Tactic.Abel

namespace R221_3

/-- Pollard's Kangaroo tame-wild collision discrete-log extraction over any AddCommGroup:
    if (b + dT) • G0 = Y + dW • G0, then Y = (b + dT - dW) • G0. -/
theorem kangaroo_collision_extract {G : Type*} [AddCommGroup G] (G0 Y : G) (b dT dW : ℤ)
    (hcoll : (b + dT) • G0 = Y + dW • G0) :
    Y = (b + dT - dW) • G0 := by
  have h := sub_eq_zero.mpr hcoll.symm
  apply sub_eq_zero.mp
  rw [sub_zsmul, ← h]
  abel

end R221_3

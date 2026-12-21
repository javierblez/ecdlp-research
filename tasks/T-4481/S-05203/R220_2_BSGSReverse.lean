import Mathlib.Algebra.Group.Defs
import Mathlib.Tactic.Abel

namespace R220_2

/-- Shanks BSGS reverse discrete-log extraction over any AddCommGroup:
    if Y - i • (m • G0) = j • G0, then Y = (i * m + j) • G0. -/
theorem bsgs_reverse_extract {G : Type*} [AddCommGroup G] (G0 Y : G) (i j m : ℤ)
    (hcoll : Y - i • (m • G0) = j • G0) : Y = (i * m + j) • G0 := by
  have h := sub_eq_zero.mpr hcoll
  apply sub_eq_zero.mp
  rw [add_zsmul, mul_zsmul, ← h]
  abel

end R220_2

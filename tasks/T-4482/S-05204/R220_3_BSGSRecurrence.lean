import Mathlib.Algebra.Group.Defs
import Mathlib.Tactic.Abel

namespace R220_3

/-- Shanks BSGS giant-step iteration recurrence over any AddCommGroup:
    (Y - i • (m • G0)) - m • G0 = Y - (i + 1) • (m • G0). -/
theorem bsgs_giant_step {G : Type*} [AddCommGroup G] (G0 Y : G) (i m : ℤ) :
    (Y - i • (m • G0)) - m • G0 = Y - (i + 1) • (m • G0) := by
  rw [add_zsmul, one_zsmul]
  abel

end R220_3

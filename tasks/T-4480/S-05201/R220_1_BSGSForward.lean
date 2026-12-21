import Mathlib.Algebra.Group.Defs
import Mathlib.Tactic.Abel

namespace R220_1

/-- Shanks BSGS forward collision identity over any AddCommGroup:
    if Y = (i * m + j) • G0, then Y - i • (m • G0) = j • G0. -/
theorem bsgs_forward_collision {G : Type*} [AddCommGroup G] (G0 Y : G) (i j m : ℤ)
    (hY : Y = (i * m + j) • G0) : Y - i • (m • G0) = j • G0 := by
  rw [hY, add_zsmul, mul_zsmul]
  abel

end R220_1

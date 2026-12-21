import Mathlib.Algebra.Group.Defs
import Mathlib.Tactic.Abel

namespace R221_2

/-- Pollard's Kangaroo wild jump distance invariant over any AddCommGroup:
    (Y + dW • G0) + s • G0 = Y + (dW + s) • G0. -/
theorem kangaroo_wild_jump {G : Type*} [AddCommGroup G] (G0 Y : G) (dW s : ℤ) :
    (Y + dW • G0) + s • G0 = Y + (dW + s) • G0 := by
  rw [add_zsmul]
  abel

end R221_2

import Mathlib.Algebra.Group.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

namespace R221_1

/-- Pollard's Kangaroo tame jump distance invariant over any AddCommGroup:
    (b + dT) • G0 + s • G0 = (b + (dT + s)) • G0. -/
theorem kangaroo_tame_jump {G : Type*} [AddCommGroup G] (G0 : G) (b dT s : ℤ) :
    (b + dT) • G0 + s • G0 = (b + (dT + s)) • G0 := by
  have h : (b + dT) + s = b + (dT + s) := by ring
  rw [← add_zsmul, h]

end R221_1

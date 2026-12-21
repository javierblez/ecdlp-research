import Mathlib.Algebra.Group.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

namespace R216_3

/-- Maurer-Wolf Squaring-DH to CDH polarization identity over any AddCommGroup:
    (2 * (a * b)) • G0 = ((a + b) ^ 2) • G0 - (a ^ 2) • G0 - (b ^ 2) • G0. -/
theorem squaring_dh_polarize {G : Type*} [AddCommGroup G] (G0 : G) (a b : ℤ) :
    (2 * (a * b)) • G0 = ((a + b) ^ 2) • G0 - (a ^ 2) • G0 - (b ^ 2) • G0 := by
  have h : 2 * (a * b) = (a + b) ^ 2 - a ^ 2 - b ^ 2 := by ring
  rw [h, sub_zsmul, sub_zsmul]
  abel

end R216_3

import Mathlib.Algebra.Group.Defs
import Mathlib.Tactic.Ring

namespace R216_2

/-- Multiplicative CDH rerandomization identity over any AddCommGroup:
    ((c1 * a) * (c2 * b)) • G0 = (c1 * c2) • ((a * b) • G0). -/
theorem cdh_mult_rerand {G : Type*} [AddCommGroup G] (G0 : G) (a b c1 c2 : ℤ) :
    ((c1 * a) * (c2 * b)) • G0 = (c1 * c2) • ((a * b) • G0) := by
  have h : (c1 * a) * (c2 * b) = (c1 * c2) * (a * b) := by ring
  rw [h, mul_zsmul]

end R216_2

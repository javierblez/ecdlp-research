import Mathlib.Algebra.Group.Defs
import Mathlib.Tactic.Abel

namespace R215_2

/-- Feldman verifiable secret sharing commitment check over any AddCommGroup:
    (a0 + a1 * x) • G0 = a0 • G0 + x • (a1 • G0). -/
theorem feldman_vss_check {G : Type*} [AddCommGroup G] (G0 : G) (a0 a1 x : ℤ) :
    (a0 + a1 * x) • G0 = a0 • G0 + x • (a1 • G0) := by
  rw [add_zsmul, mul_comm a1 x, mul_zsmul]

end R215_2

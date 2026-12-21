import Mathlib.Algebra.Group.Defs
import Mathlib.Tactic.Abel

namespace R218_1

/-- Pollard's rho additive walk step invariant over any AddCommGroup:
    (a • G0 + b • Y) + G0 = (a + 1) • G0 + b • Y. -/
theorem rho_add_step {G : Type*} [AddCommGroup G] (G0 Y : G) (a b : ℤ) :
    (a • G0 + b • Y) + G0 = (a + 1) • G0 + b • Y := by
  rw [add_zsmul, one_zsmul]
  abel

end R218_1

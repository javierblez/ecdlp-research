import Mathlib.Algebra.Group.Defs
import Mathlib.Tactic.Abel

namespace R218_2

/-- Pollard's rho doubling step invariant over any AddCommGroup. -/
theorem rho_dbl_step {G : Type*} [AddCommGroup G] (G0 Y : G) (a b : ℤ) :
    (2 : ℤ) • (a • G0 + b • Y) = (2 * a) • G0 + (2 * b) • Y := by
  simp only [zsmul_add, ← mul_zsmul]

end R218_2

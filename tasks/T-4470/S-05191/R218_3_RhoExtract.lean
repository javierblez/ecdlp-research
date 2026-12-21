import Mathlib.Algebra.Group.Defs
import Mathlib.Tactic.Abel

namespace R218_3

/-- Pollard's rho collision ECDLP extraction identity over any AddCommGroup. -/
theorem rho_collision_extract {G : Type*} [AddCommGroup G] (G0 Y : G) (a1 b1 a2 b2 : ℤ)
    (hcoll : a1 • G0 + b1 • Y = a2 • G0 + b2 • Y) :
    (a1 - a2) • G0 = (b2 - b1) • Y := by
  have h := sub_eq_zero.mpr hcoll
  apply sub_eq_zero.mp
  rw [sub_zsmul, sub_zsmul, ← h]
  abel

end R218_3

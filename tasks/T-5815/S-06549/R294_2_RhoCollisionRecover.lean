import Mathlib.Tactic

namespace ECDLP.R294

/-- Pollard's Rho cycle collision `a1 • P + b1 • Q = a2 • P + b2 • Q` yields `(a1 - a2) • P = (b2 - b1) • Q`. -/
theorem rho_collision_recover {G : Type*} [AddCommGroup G]
    (P Q : G) (a1 b1 a2 b2 : ℤ)
    (h : a1 • P + b1 • Q = a2 • P + b2 • Q) :
    (a1 - a2) • P = (b2 - b1) • Q := by
  rw [sub_zsmul, sub_zsmul]
  apply sub_eq_zero.mp
  calc a1 • P + -(a2 • P) - (b2 • Q + -(b1 • Q))
      = (a1 • P + b1 • Q) - (a2 • P + b2 • Q) := by abel
    _ = 0 := sub_eq_zero.mpr h

end ECDLP.R294

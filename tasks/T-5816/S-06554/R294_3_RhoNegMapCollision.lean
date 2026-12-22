import Mathlib.Tactic

namespace ECDLP.R294

/-- Negation-map Pollard's Rho collision `R1 = -R2` yields `(a1 + a2) • P = (-(b1 + b2)) • Q`. -/
theorem rho_negmap_collision {G : Type*} [AddCommGroup G]
    (P Q : G) (a1 b1 a2 b2 : ℤ)
    (h : a1 • P + b1 • Q = -(a2 • P + b2 • Q)) :
    (a1 + a2) • P = (-(b1 + b2)) • Q := by
  rw [add_zsmul, neg_zsmul, add_zsmul]
  apply sub_eq_zero.mp
  calc a1 • P + a2 • P - -(b1 • Q + b2 • Q)
      = (a1 • P + b1 • Q) - -(a2 • P + b2 • Q) := by abel
    _ = 0 := sub_eq_zero.mpr h

end ECDLP.R294

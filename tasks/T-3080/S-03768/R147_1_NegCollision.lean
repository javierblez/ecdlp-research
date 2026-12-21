import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Tactic.Abel

/-!
# R147.1: Pollard-Rho Negation-Map Collision Extraction
Over any `AddCommGroup G`, a negation-map collision
`a1 • P + b1 • Q = -(a2 • P + b2 • Q)` yields `(a1 + a2) • P = -(b1 + b2) • Q`.
-/

theorem negation_map_collision_extract {G : Type*} [AddCommGroup G]
    (P Q : G) (a1 b1 a2 b2 : ℤ)
    (hcol : a1 • P + b1 • Q = -(a2 • P + b2 • Q)) :
    (a1 + a2) • P = -(b1 + b2) • Q := by
  apply sub_eq_zero.mp
  rw [add_zsmul, neg_zsmul, add_zsmul]
  have h0 : (a1 • P + b1 • Q) + (a2 • P + b2 • Q) = 0 := by
    rw [hcol]
    abel
  rw [← h0]
  abel

import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Tactic.Abel

/-!
# R146.1: Pollard-Rho Collision Linear-Relation Extraction
Over any `AddCommGroup G`, a collision `a1 • P + b1 • Q = a2 • P + b2 • Q`
yields `(a1 - a2) • P = (b2 - b1) • Q`.
-/

theorem pollard_rho_collision_extract {G : Type*} [AddCommGroup G]
    (P Q : G) (a1 b1 a2 b2 : ℤ)
    (hcol : a1 • P + b1 • Q = a2 • P + b2 • Q) :
    (a1 - a2) • P = (b2 - b1) • Q := by
  apply sub_eq_zero.mp
  rw [sub_zsmul, sub_zsmul]
  have h0 : (a1 • P + b1 • Q) - (a2 • P + b2 • Q) = 0 := sub_eq_zero.mpr hcol
  rw [← h0]
  abel

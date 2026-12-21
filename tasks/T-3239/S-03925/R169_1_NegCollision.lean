import Mathlib.Algebra.Group.Defs
import Mathlib.Tactic.Abel

/-!
# R169.1: Negation-Quotient Pollard-Rho Collision Extraction
In any `AddCommGroup G`, if `a1 • P + b1 • Q = -(a2 • P + b2 • Q)`, then
`(a1 + a2) • P + (b1 + b2) • Q = 0`.
-/

theorem pollard_negmap_collision {G : Type*} [AddCommGroup G] (P Q : G) (a1 b1 a2 b2 : ℤ)
    (hcol : a1 • P + b1 • Q = -(a2 • P + b2 • Q)) :
    (a1 + a2) • P + (b1 + b2) • Q = 0 := by
  rw [add_zsmul, add_zsmul]
  have h0 : (a1 • P + b1 • Q) + (a2 • P + b2 • Q) = 0 := by
    rw [hcol]; abel
  calc a1 • P + a2 • P + (b1 • Q + b2 • Q)
      = (a1 • P + b1 • Q) + (a2 • P + b2 • Q) := by abel
    _ = 0 := h0

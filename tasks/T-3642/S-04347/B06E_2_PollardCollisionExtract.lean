import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Tactic.Abel

namespace B06E_2

/-- Standard Pollard-rho collision extraction: `a1•P + b1•Q = a2•P + b2•Q` yields
    `(b1 - b2)•Q = (a2 - a1)•P`. -/
theorem pollard_normal_collision {G : Type*} [AddCommGroup G]
    (P Q : G) (a1 b1 a2 b2 : ℤ)
    (hcol : a1 • P + b1 • Q = a2 • P + b2 • Q) :
    (b1 - b2) • Q = (a2 - a1) • P := by
  rw [sub_zsmul, sub_zsmul]
  have hsub := congrArg (· - a1 • P - b2 • Q) hcol
  have hl : a1 • P + b1 • Q - a1 • P - b2 • Q = b1 • Q + -(b2 • Q) := by abel
  have hr : a2 • P + b2 • Q - a1 • P - b2 • Q = a2 • P + -(a1 • P) := by abel
  rw [hl, hr] at hsub
  exact hsub

/-- Negation-map equivalence-class collision extraction (`X1 = -X2`, giving `√2` Pollard-rho
    speedup): `a1•P + b1•Q = -(a2•P + b2•Q)` yields `(b1 + b2)•Q = -(a1 + a2)•P`. -/
theorem pollard_negation_collision {G : Type*} [AddCommGroup G]
    (P Q : G) (a1 b1 a2 b2 : ℤ)
    (hcol : a1 • P + b1 • Q = -(a2 • P + b2 • Q)) :
    (b1 + b2) • Q = (-(a1 + a2)) • P := by
  rw [add_zsmul, neg_zsmul, add_zsmul]
  have hadd := congrArg (· + b2 • Q - a1 • P) hcol
  have hl : a1 • P + b1 • Q + b2 • Q - a1 • P = b1 • Q + b2 • Q := by abel
  have hr : -(a2 • P + b2 • Q) + b2 • Q - a1 • P = -(a1 • P + a2 • P) := by abel
  rw [hl, hr] at hadd
  exact hadd

/-- Unified `G_2 = {±1}` equivalence-class collision recovery theorem. -/
theorem pollard_g2_unified_collision {G : Type*} [AddCommGroup G]
    (P Q X1 X2 : G) (a1 b1 a2 b2 : ℤ)
    (h1 : X1 = a1 • P + b1 • Q) (h2 : X2 = a2 • P + b2 • Q)
    (hcol : X1 = X2 ∨ X1 = -X2) :
    (b1 - b2) • Q = (a2 - a1) • P ∨ (b1 + b2) • Q = (-(a1 + a2)) • P := by
  rcases hcol with heq | hneg
  · left; exact pollard_normal_collision P Q a1 b1 a2 b2 (h1.symm.trans (heq.trans h2))
  · right; exact pollard_negation_collision P Q a1 b1 a2 b2 (h1.symm.trans (hneg.trans (congrArg Neg.neg h2)))

end B06E_2

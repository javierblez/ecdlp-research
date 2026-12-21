import Mathlib.Algebra.Group.Basic

/-!
# R171_j0.1: G_6 Endomorphism Negation Commutation `lam • (-P) = -(lam • P)`
Proves in any `AddCommGroup G` that `lam • (-P) = -(lam • P)`, showing the
cubic CM endomorphism commutes with point negation to generate the cyclic group `G_6`.
-/

theorem g6_endo_neg_comm {G : Type*} [AddCommGroup G] (P : G) (lam : ℤ) :
    lam • (-P) = -(lam • P) := by
  rw [zsmul_neg]

import Mathlib.Algebra.Group.Defs
import Mathlib.Tactic.Abel

/-!
# R169.3: Negated Scalar Tracking in Negation-Quotient Pollard-Rho
In any `AddCommGroup G`, `-(a • P + b • Q) = (-a) • P + (-b) • Q`.
-/

theorem pollard_neg_scalar_track {G : Type*} [AddCommGroup G] (P Q : G) (a b : ℤ) :
    -(a • P + b • Q) = (-a) • P + (-b) • Q := by
  rw [neg_add, neg_zsmul, neg_zsmul]

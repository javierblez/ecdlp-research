import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

/-!
# R157.2: Bernstein-Lange d-Free Twisted Edwards Doubling Denominators
Over any commutative ring `R`, on `a*x^2 + y^2 = 1 + d*x^2*y^2`, both doubling
denominators `1 + d*x^2*y^2` and `1 - d*x^2*y^2` eliminate `d` identically.
-/

theorem edwards_double_denom_identity {R : Type*} [CommRing R] (a d x y : R)
    (hcur : a * x ^ 2 + y ^ 2 = 1 + d * x ^ 2 * y ^ 2) :
    (1 + d * x ^ 2 * y ^ 2 = a * x ^ 2 + y ^ 2) ∧
    (1 - d * x ^ 2 * y ^ 2 = 2 - (a * x ^ 2 + y ^ 2)) := by
  refine ⟨hcur.symm, ?_⟩
  calc 1 - d * x ^ 2 * y ^ 2 = 2 - (1 + d * x ^ 2 * y ^ 2) := by ring
    _ = 2 - (a * x ^ 2 + y ^ 2) := by rw [← hcur]

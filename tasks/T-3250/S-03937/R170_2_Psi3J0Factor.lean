import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

/-!
# R170.2: j=0 3-Division Polynomial Factorization psi_3(x) = 3*x*(x^3 + 4*b)
Over any commutative ring `R`, `3 * x^4 + 12 * b * x = 3 * x * (x^3 + 4 * b)`.
-/

theorem psi3_j0_factorization {R : Type*} [CommRing R] (b x : R) :
    3 * x ^ 4 + 12 * b * x = 3 * x * (x ^ 3 + 4 * b) := by
  ring

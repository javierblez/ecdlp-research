import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

/-!
# R157_j0.2: j=0 4-Division Polynomial Quadratic Completion
Over any commutative ring `R`,
`(x^3 + 10*b)^2 - 108*b^2 = x^6 + 20*b*x^3 - 8*b^2`.
-/

theorem j0_psi4_quad_completion {R : Type*} [CommRing R] (b x : R) :
    (x ^ 3 + 10 * b) ^ 2 - 108 * b ^ 2 = x ^ 6 + 20 * b * x ^ 3 - 8 * b ^ 2 := by
  ring

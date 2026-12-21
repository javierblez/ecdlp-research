import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

/-!
# R166_j0.1: Eisenstein Quadratic Norm Positivity Identity
Proves over any `CommRing R` that `4 * (a^2 - a*b + b^2) = (2*a - b)^2 + 3*b^2`,
establishing positive-definiteness of the Eisenstein endomorphism ring norm on `j=0` curves.
-/

theorem eisenstein_norm_quad_id {R : Type*} [CommRing R] (a b : R) :
    4 * (a ^ 2 - a * b + b ^ 2) = (2 * a - b) ^ 2 + 3 * b ^ 2 := by
  ring

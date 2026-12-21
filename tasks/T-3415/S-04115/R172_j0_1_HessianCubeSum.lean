import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

/-!
# R172_j0.1: Hessian Cubic Curve Cube-Sum Factorization Identity
Proves over any `CommRing R` that
`u^3 + v^3 + w^3 - 3*u*v*w = (u + v + w) * (u^2 + v^2 + w^2 - u*v - v*w - w*u)`,
linking the Hessian form of `j=0` curves to the three 3-torsion inflection lines.
-/

theorem hessian_cube_sum_factor {R : Type*} [CommRing R] (u v w : R) :
    u ^ 3 + v ^ 3 + w ^ 3 - 3 * u * v * w =
      (u + v + w) * (u ^ 2 + v ^ 2 + w ^ 2 - u * v - v * w - w * u) := by
  ring

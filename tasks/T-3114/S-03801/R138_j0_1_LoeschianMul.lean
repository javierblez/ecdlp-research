import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

/-!
# R138_j0.1: Loeschian Quadratic-Form Composition Law (D = -3)
Over any commutative ring `R`, `(a^2 + 3*b^2) * (c^2 + 3*d^2) = (a*c - 3*b*d)^2 + 3*(a*d + b*c)^2`.
-/

theorem loeschian_norm_multiplicative {R : Type*} [CommRing R] (a b c d : R) :
    (a ^ 2 + 3 * b ^ 2) * (c ^ 2 + 3 * d ^ 2) =
      (a * c - 3 * b * d) ^ 2 + 3 * (a * d + b * c) ^ 2 := by
  ring

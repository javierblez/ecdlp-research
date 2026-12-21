import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

/-!
# R161.3: Exact 3-Limb Polynomial Multiplication Expansion
Over any commutative ring `R`,
`(a0 + a1*B + a2*B^2)*(b0 + b1*B + b2*B^2) = a0*b0 + (a0*b1 + a1*b0)*B + (a0*b2 + a1*b1 + a2*b0)*B^2 + (a1*b2 + a2*b1)*B^3 + (a2*b2)*B^4`.
-/

theorem three_limb_poly_mul {R : Type*} [CommRing R] (a0 a1 a2 b0 b1 b2 B : R) :
    (a0 + a1 * B + a2 * B ^ 2) * (b0 + b1 * B + b2 * B ^ 2) =
    a0 * b0 + (a0 * b1 + a1 * b0) * B + (a0 * b2 + a1 * b1 + a2 * b0) * B ^ 2 +
    (a1 * b2 + a2 * b1) * B ^ 3 + (a2 * b2) * B ^ 4 := by
  ring

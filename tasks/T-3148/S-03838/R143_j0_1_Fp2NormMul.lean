import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

/-!
# R143_j0.1: F_{p^2} Norm Homomorphism N(z1 * z2) = N(z1) * N(z2)
Over any commutative ring `R`, `(a^2 + b^2) * (c^2 + d^2) = (a*c - b*d)^2 + (a*d + b*c)^2`.
-/

theorem fp2_norm_multiplicative {R : Type*} [CommRing R] (a b c d : R) :
    (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) = (a * c - b * d) ^ 2 + (a * d + b * c) ^ 2 := by
  ring

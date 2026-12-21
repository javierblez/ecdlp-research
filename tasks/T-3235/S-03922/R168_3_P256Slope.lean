import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

/-!
# R168.3: NIST P-256 a = -3 Tangent Slope Factorization
Over any commutative ring `R`, `3 * X^2 + (-3) * Z^2 = 3 * (X - Z) * (X + Z)`.
-/

theorem p256_tangent_slope_factor {R : Type*} [CommRing R] (X Z : R) :
    3 * X ^ 2 + (-3) * Z ^ 2 = 3 * (X - Z) * (X + Z) := by
  ring

import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

/-!
# R163.3: Montgomery Differential xADD Cross-Product Identity
Over any commutative ring `R`,
`((X1-Z1)*(X2+Z2) + (X1+Z1)*(X2-Z2))^2 - ((X1-Z1)*(X2+Z2) - (X1+Z1)*(X2-Z2))^2 = 4*(X1^2-Z1^2)*(X2^2-Z2^2)`.
-/

theorem montgomery_xadd_cross_product {R : Type*} [CommRing R] (X1 Z1 X2 Z2 : R) :
    ((X1 - Z1) * (X2 + Z2) + (X1 + Z1) * (X2 - Z2)) ^ 2 -
    ((X1 - Z1) * (X2 + Z2) - (X1 + Z1) * (X2 - Z2)) ^ 2 =
    4 * (X1 ^ 2 - Z1 ^ 2) * (X2 ^ 2 - Z2 ^ 2) := by
  ring

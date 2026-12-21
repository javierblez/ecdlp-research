import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

/-!
# R163.2: Montgomery Projective xDBL Square-Difference & Product Identities
Over any commutative ring `R`, `(X + Z)^2 - (X - Z)^2 = 4*X*Z` and
`(X + Z)^2 * (X - Z)^2 = (X^2 - Z^2)^2`.
-/

theorem montgomery_xdbl_identities {R : Type*} [CommRing R] (X Z : R) :
    ((X + Z) ^ 2 - (X - Z) ^ 2 = 4 * X * Z) ∧
    ((X + Z) ^ 2 * (X - Z) ^ 2 = (X ^ 2 - Z ^ 2) ^ 2) := by
  constructor <;> ring

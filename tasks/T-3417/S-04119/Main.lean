import Mathlib

theorem j0_psi3_factorization {R : Type*} [CommRing R] (x b : R) :
    3 * x ^ 4 + 12 * b * x = 3 * x * (x ^ 3 + 4 * b) := by
  ring

import Mathlib

theorem j0_inflection_tangent_identity {R : Type*} [CommRing R] (x b : R) :
    3 * x ^ 2 * (x ^ 3 + 4 * b) - 3 * x ^ 5 = 12 * b * x ^ 2 := by
  ring

import Mathlib

theorem fixed_point_factorization (R : Type*) [CommRing R] (b u : R) :
    u * (u - 8 * b) ^ 3 - u * (64 * (u + b) ^ 3) = -9 * u * (u + 4 * b) * (7 * u ^ 2 - 4 * b * u + 16 * b ^ 2) := by
  ring_nf
  <;> rfl

theorem discriminant_identity (R : Type*) [CommRing R] (b : R) :
    (-4 * b) ^ 2 - 4 * 7 * (16 * b ^ 2) = -3 * (12 * b) ^ 2 := by
  ring_nf
  <;> rfl

theorem derivative_numerator_identity (R : Type*) [CommRing R] (b u : R) :
    ((u - 8 * b) ^ 3 + 3 * u * (u - 8 * b) ^ 2) * (u + b) - 3 * u * (u - 8 * b) ^ 3 = (u - 8 * b) ^ 2 * (u ^ 2 + 20 * b * u - 8 * b ^ 2) := by
  ring_nf
  <;> rfl
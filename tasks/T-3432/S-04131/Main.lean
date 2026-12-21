import Mathlib

theorem bls12_scaled_cornacchia_norm {R : Type*} [CommRing R] (x : R) :
    4 * ((x - 1) ^ 2 * (x ^ 4 - x ^ 2 + 1) + 3 * x) =
      3 * (x + 1) ^ 2 + (x - 1) ^ 2 * (2 * x ^ 2 - 1) ^ 2 := by
  ring

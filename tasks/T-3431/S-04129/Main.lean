import Mathlib

theorem bls12_group_order_divisibility {R : Type*} [CommRing R] (x : R) :
    ((x - 1) ^ 2 * (x ^ 4 - x ^ 2 + 1) + 3 * x) + 3 - 3 * (x + 1) =
      (x - 1) ^ 2 * (x ^ 4 - x ^ 2 + 1) := by
  ring

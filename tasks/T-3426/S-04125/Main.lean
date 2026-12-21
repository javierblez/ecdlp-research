import Mathlib

theorem bn_phi12_divisibility {R : Type*} [CommRing R] (x : R) :
    ((6 * x ^ 2 + 1) - 1) ^ 4 - ((6 * x ^ 2 + 1) - 1) ^ 2 + 1 =
      (36 * x ^ 4 + 36 * x ^ 3 + 18 * x ^ 2 + 6 * x + 1) *
        (36 * x ^ 4 - 36 * x ^ 3 + 18 * x ^ 2 - 6 * x + 1) := by
  ring

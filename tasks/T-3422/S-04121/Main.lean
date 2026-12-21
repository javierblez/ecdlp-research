import Mathlib

theorem montgomery_four_xz_identity {R : Type*} [CommRing R] (x z : R) :
    (x + z) ^ 2 - (x - z) ^ 2 = 4 * x * z := by
  ring

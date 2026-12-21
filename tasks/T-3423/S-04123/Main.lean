import Mathlib

theorem montgomery_xadd_cross_term {R : Type*} [CommRing R] (x1 z1 x2 z2 : R) :
    (x1 - z1) * (x2 + z2) + (x1 + z1) * (x2 - z2) = 2 * (x1 * x2 - z1 * z2) := by
  ring

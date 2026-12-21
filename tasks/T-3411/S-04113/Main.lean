import Mathlib

theorem g6_squared_walk_scaling {R : Type*} [CommRing R] (W : R) :
    (6 * W) ^ 2 = 36 * W ^ 2 := by
  ring

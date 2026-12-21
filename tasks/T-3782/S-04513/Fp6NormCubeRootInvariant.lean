import Mathlib

theorem fp6_norm_cube_root_invariant {R : Type*} [CommRing R]
    (g a1 : R) (h : g ^ 3 = 1) :
    (g * a1) ^ 3 = a1 ^ 3 := by
  calc
    (g * a1) ^ 3 = g ^ 3 * a1 ^ 3 := by ring
    _ = a1 ^ 3 := by rw [h]; ring

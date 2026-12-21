import Mathlib

theorem j0_cube_root_sq (w : ℤ) (h : w ^ 3 = 1) :
    (w ^ 2) ^ 3 = 1 := by
  calc
    (w ^ 2) ^ 3 = (w ^ 3) ^ 2 := by ring
    _ = 1 := by simp [h]

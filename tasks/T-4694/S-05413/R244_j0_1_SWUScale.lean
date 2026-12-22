import Mathlib.Tactic

namespace SWUCubicScale

theorem swu_g_t_cube_scale {R : Type*} [CommRing R]
    (A B t X1 : R) (h : A * (t ^ 2 + t) * X1 + B * (t ^ 2 + t + 1) = 0) :
    (t * X1) ^ 3 + A * (t * X1) + B = t ^ 3 * (X1 ^ 3 + A * X1 + B) := by
  linear_combination (1 - t) * h

end SWUCubicScale

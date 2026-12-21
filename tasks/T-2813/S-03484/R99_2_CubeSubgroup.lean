import Mathlib

namespace R99_2_CubeSubgroup

/-- Exact `G_3` orbit x-coordinate trace-zero sum on `j = 0` curves:
whenever `beta^2 + beta + 1 = 0` in `ZMod p`, `x + beta * x + beta^2 * x = 0`. -/
theorem g3_orbit_x_sum_zero (p : ℕ) (beta x : ZMod p) (h : beta ^ 2 + beta + 1 = 0) :
    x + beta * x + beta ^ 2 * x = 0 := by
  linear_combination x * h

/-- Exact `G_3` orbit x-coordinate product invariance:
whenever `beta^3 = 1`, `x * (beta * x) * (beta^2 * x) = x^3`. -/
theorem g3_orbit_x_prod_cube (p : ℕ) (beta x : ZMod p) (h : beta ^ 3 = 1) :
    x * (beta * x) * (beta ^ 2 * x) = x ^ 3 := by
  calc x * (beta * x) * (beta ^ 2 * x) = beta ^ 3 * x ^ 3 := by ring
    _ = 1 * x ^ 3 := by rw [h]
    _ = x ^ 3 := one_mul _

end R99_2_CubeSubgroup

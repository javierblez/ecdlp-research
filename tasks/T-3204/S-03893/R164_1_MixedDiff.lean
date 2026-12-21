import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

/-!
# R164.1: Jacobian Mixed-Addition Coordinate Difference Scaling
Over any commutative ring `R`, if `X1 = x1 * Z1^2` and `Y1 = y1 * Z1^3`, then
`x2*Z1^2 - X1 = (x2 - x1)*Z1^2` and `y2*Z1^3 - Y1 = (y2 - y1)*Z1^3`.
-/

theorem jacobian_mixed_diff_scale {R : Type*} [CommRing R] (x1 y1 x2 y2 Z1 X1 Y1 : R)
    (hX : X1 = x1 * Z1 ^ 2) (hY : Y1 = y1 * Z1 ^ 3) :
    (x2 * Z1 ^ 2 - X1 = (x2 - x1) * Z1 ^ 2) ∧
    (y2 * Z1 ^ 3 - Y1 = (y2 - y1) * Z1 ^ 3) := by
  rw [hX, hY]
  constructor <;> ring

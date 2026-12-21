import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

/-!
# R164.2: Jacobian Mixed-Addition X3 Projection Identity
Over any commutative ring `R`,
`((y2-y1)*Z1^3)^2 - ((x2-x1)*Z1^2)^3 - 2*(x1*Z1^2)*((x2-x1)*Z1^2)^2 = ((y2-y1)^2 - (x1+x2)*(x2-x1)^2)*Z1^6`.
-/

theorem jacobian_mixed_x3_proj {R : Type*} [CommRing R] (x1 y1 x2 y2 Z1 : R) :
    ((y2 - y1) * Z1 ^ 3) ^ 2 - ((x2 - x1) * Z1 ^ 2) ^ 3 -
    2 * (x1 * Z1 ^ 2) * ((x2 - x1) * Z1 ^ 2) ^ 2 =
    ((y2 - y1) ^ 2 - (x1 + x2) * (x2 - x1) ^ 2) * Z1 ^ 6 := by
  ring

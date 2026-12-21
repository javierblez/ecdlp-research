import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

/-!
# R164.3: Jacobian Mixed-Addition Y3 Projection Identity
Over any commutative ring `R`, the Jacobian mixed-addition `Y3` coordinate
scales cleanly by `Z1^9` relative to the affine chord `y3` numerator.
-/

theorem jacobian_mixed_y3_proj {R : Type*} [CommRing R] (x1 y1 x2 y2 Z1 : R) :
    ((y2 - y1) * Z1 ^ 3) *
      ((x1 * Z1 ^ 2) * ((x2 - x1) * Z1 ^ 2) ^ 2 -
       (((y2 - y1) * Z1 ^ 3) ^ 2 - ((x2 - x1) * Z1 ^ 2) ^ 3 -
        2 * (x1 * Z1 ^ 2) * ((x2 - x1) * Z1 ^ 2) ^ 2)) -
    (y1 * Z1 ^ 3) * ((x2 - x1) * Z1 ^ 2) ^ 3 =
    ((y2 - y1) * (x1 * (x2 - x1) ^ 2 - ((y2 - y1) ^ 2 - (x1 + x2) * (x2 - x1) ^ 2)) -
     y1 * (x2 - x1) ^ 3) * Z1 ^ 9 := by
  ring

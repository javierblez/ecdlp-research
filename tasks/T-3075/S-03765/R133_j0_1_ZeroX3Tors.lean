import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

/-!
# R133_j0.1: j=0 Inflection Point (0, sqrt(b)) Triple-Root Tangent Identity
At `x = 0` with `y^2 = b`, the horizontal tangent `Y = y` intersects
`Y^2 = X^3 + b` in `-X^3 = 0`, establishing `(0, y)` as an inflection point (`3*P = O`).
-/

theorem j0_zero_x_inflection {R : Type*} [CommRing R] (b y X : R)
    (h : y ^ 2 = b) :
    y ^ 2 - (X ^ 3 + b) = -X ^ 3 := by
  rw [h]
  ring

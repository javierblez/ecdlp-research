/-
T-9029: Signed cube sum identity over commutative rings.

For any commutative ring R and all x, y in R:
  (x + y)^3 + (x - y)^3 = 2 * x * (x^2 + 3 * y^2)

This is the two-term polarization of the cube map: expanding the two
binomial cubes, the degree-2 and degree-0 cross terms cancel in pairs
(+3x^2*y with -3x^2*y, +3x*y^2 with -3x*y^2, +y^3 with -y^3) and the
remaining pure-x terms double, which is exactly what the ring tactic
verifies against the binomial ring axioms of Mathlib's CommRing.
-/

import Mathlib.Tactic

variable {R : Type*} [CommRing R]

/-- Signed cube sum identity: the odd cross terms cancel, the even terms double. -/
theorem signed_cube_sum (x y : R) :
    (x + y) ^ 3 + (x - y) ^ 3 = 2 * x * (x ^ 2 + 3 * y ^ 2) := by
  ring

/-- The same identity stated with explicit sign decomposition of the cubes. -/
theorem signed_cube_sum' (x y : R) :
    (x + y) ^ 3 + (x - y) ^ 3 = 2 * x ^ 3 + 6 * x * y ^ 2 := by
  ring

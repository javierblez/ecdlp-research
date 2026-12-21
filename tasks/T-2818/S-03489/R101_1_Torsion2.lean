import Mathlib

namespace R101_1_Torsion2

/-- Exact 2-torsion cubic-residue characterization on `y^2 = x^3 + b` over any `CommRing`:
`(x, 0)` lies on the curve iff `x^3 = -b`. -/
theorem j0_two_torsion_iff_cube {R : Type*} [CommRing R] (b x : R) :
    (0 : R) ^ 2 = x ^ 3 + b ↔ x ^ 3 = -b := by
  constructor
  · intro h; linear_combination -h
  · intro h; linear_combination -h

/-- Negation of a cubic residue is a cubic residue: `(-x)^3 = -(x^3)`. -/
theorem neg_cube_eq {R : Type*} [CommRing R] (x : R) :
    (-x) ^ 3 = -(x ^ 3) := by
  ring

end R101_1_Torsion2

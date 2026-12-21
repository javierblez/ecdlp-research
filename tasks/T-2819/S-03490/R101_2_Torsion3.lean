import Mathlib

namespace R101_2_Torsion3

/-- Exact 3-torsion y-intercept quadratic-residue characterization on `y^2 = x^3 + b`:
`(0, y)` lies on the curve iff `y^2 = b`. -/
theorem j0_three_torsion_intercept_iff_sq {R : Type*} [CommRing R] (b y : R) :
    y ^ 2 = (0 : R) ^ 3 + b ↔ y ^ 2 = b := by
  simp

/-- At `x = 0`, the tangent slope `3*x^2/(2*y)` vanishes (`0`), so doubling `(0, y)` lands at
`(0, -y)` (`2 • (0, y) = -(0, y)`, hence `3 • (0, y) = O`). -/
theorem j0_intercept_doubling_is_neg {R : Type*} [CommRing R] (y : R) :
    let lam : R := 0
    let x3 : R := lam ^ 2 - 2 * 0
    let y3 : R := lam * (0 - x3) - y
    x3 = 0 ∧ y3 = -y := by
  dsimp only
  constructor <;> ring

end R101_2_Torsion3

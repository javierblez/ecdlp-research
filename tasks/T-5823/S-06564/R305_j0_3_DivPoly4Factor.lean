import Mathlib.Tactic

namespace ECDLP.R305J0

/-- Exact 4-division polynomial factor `Y3 = x^6 + 20*b*x^3 - 8*b^2 = psi_4(x, y)/(4*y)` for `j = 0` doubling. -/
theorem j0_divpoly4_factor {R : Type*} [CommRing R]
    (x y b : R) (h : y ^ 2 = x ^ 3 + b) :
    let M := 3 * x ^ 2
    let S := 4 * x * y ^ 2
    let X3 := M ^ 2 - 2 * S
    let Y3 := M * (S - X3) - 8 * y ^ 4
    Y3 = x ^ 6 + 20 * b * x ^ 3 - 8 * b ^ 2 := by
  dsimp only
  linear_combination (36 * x ^ 3 - 8 * (y ^ 2 + x ^ 3 + b)) * h

end ECDLP.R305J0

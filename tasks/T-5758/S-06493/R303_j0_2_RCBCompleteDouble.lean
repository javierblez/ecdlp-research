import Mathlib.Tactic

namespace ECDLP.R303J0

/-- Renes-Costello-Batina (2016) complete projective doubling for `j = 0` (`a = 0`) preserves `Y^2*Z = X^3 + b*Z^3`. -/
theorem j0_rcb_complete_double {R : Type*} [CommRing R]
    (X Y Z b : R) (h : Y ^ 2 * Z = X ^ 3 + b * Z ^ 3) :
    let X3 := 2 * X * Y * (Y ^ 2 - 9 * b * Z ^ 2)
    let Y3 := Y ^ 4 + 18 * b * Y ^ 2 * Z ^ 2 - 27 * b ^ 2 * Z ^ 4
    let Z3 := 8 * Y ^ 3 * Z
    Y3 ^ 2 * Z3 = X3 ^ 3 + b * Z3 ^ 3 := by
  dsimp only
  linear_combination 8 * Y ^ 3 * (Y ^ 2 - 9 * b * Z ^ 2) ^ 3 * h

end ECDLP.R303J0

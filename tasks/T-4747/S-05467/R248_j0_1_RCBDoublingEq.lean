import Mathlib.Tactic

namespace ECDLP.R248J0

/-- Renes-Costello-Batina (2016) complete projective doubling formula for j=0 curves (a = 0):
    given `Y^2 * Z = X^3 + b * Z^3`, setting
    `X3 = 2 * X * Y * (Y^2 - 9 * b * Z^2)`,
    `Y3 = Y^4 + 18 * b * Y^2 * Z^2 - 27 * b^2 * Z^4`,
    `Z3 = 8 * Y^3 * Z`,
    satisfies `Y3^2 * Z3 = X3^3 + b * Z3^3`. -/
theorem rcb_j0_proj_doubling_eq {R : Type*} [CommRing R]
    (X Y Z b : R)
    (hE : Y ^ 2 * Z = X ^ 3 + b * Z ^ 3) :
    (Y ^ 4 + 18 * b * Y ^ 2 * Z ^ 2 - 27 * b ^ 2 * Z ^ 4) ^ 2 * (8 * Y ^ 3 * Z) =
      (2 * X * Y * (Y ^ 2 - 9 * b * Z ^ 2)) ^ 3 + b * (8 * Y ^ 3 * Z) ^ 3 := by
  linear_combination 8 * Y ^ 3 * (Y ^ 2 - 9 * b * Z ^ 2) ^ 3 * hE

end ECDLP.R248J0

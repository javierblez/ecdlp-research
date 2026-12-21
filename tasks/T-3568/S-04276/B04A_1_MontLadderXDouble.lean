import Mathlib.Tactic.Ring

namespace B04A_1

/-- Exact affine-to-x-only Montgomery doubling numerator identity: on `B*y^2 = x^3 + A*x^2 + x`,
    clearing `4*B*y^2` from `x([2]P) = (3x^2 + 2Ax + 1)^2 / (4*B*y^2) - A - 2x` yields `(x^2 - 1)^2`. -/
theorem mont_xdbl_numerator {R : Type*} [CommRing R] (A B x y : R)
    (h : B * y ^ 2 = x ^ 3 + A * x ^ 2 + x) :
    (3 * x ^ 2 + 2 * A * x + 1) ^ 2 - 4 * (A + 2 * x) * (B * y ^ 2) = (x ^ 2 - 1) ^ 2 := by
  rw [h]
  ring

/-- Constant-time Montgomery ladder projective doubling formulas (`a24 = (A + 2)/4` cleared):
    `X2 = (X + Z)^2 * (X - Z)^2 = (X^2 - Z^2)^2` and
    `4 * ((X+Z)^2 - (X-Z)^2) * (X-Z)^2 + (A+2) * ((X+Z)^2 - (X-Z)^2)^2 = 16*X*Z*(X^2 + A*X*Z + Z^2)`. -/
theorem mont_xdbl_projective_a24 {R : Type*} [CommRing R] (A X Z : R) :
    let u := (X + Z) ^ 2
    let v := (X - Z) ^ 2
    let w := u - v
    u * v = (X ^ 2 - Z ^ 2) ^ 2 ∧
    4 * w * v + (A + 2) * w ^ 2 = 16 * X * Z * (X ^ 2 + A * X * Z + Z ^ 2) := by
  dsimp only
  constructor <;> ring

end B04A_1

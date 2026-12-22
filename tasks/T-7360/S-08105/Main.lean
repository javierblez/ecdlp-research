import Mathlib

/-!
# `ECDLP.R352J0.H1` — `a = 0` Jacobian doubling preserves `Y^2 = X^3 + b Z^6`

On a `j = 0` curve in weighted-projective Jacobian coordinates
`(X : Y : Z) ↦ (X/Z^2, Y/Z^3)`, the curve equation is `Y^2 = X^3 + b Z^6`.
The inversion-free doubling formulas
`M = 3X^2`, `S = 4XY^2`, `T = 8Y^4`, `X3 = M^2 - 2S`, `Y3 = M(S - X3) - T`,
`Z3 = 2YZ` satisfy the exact polynomial defect identity

  `Y3^2 - (X3^3 + b Z3^6) = 64 Y^6 (Y^2 - (X^3 + b Z^6))`,

so every point of `Y^2 = X^3 + b Z^6` is mapped to another point of the same
curve, over an arbitrary commutative ring (no division, no characteristic
assumption).  `ECDLP.R352J0.H1` is the preservation statement.
-/

namespace ECDLP
namespace R352J0

/-- Exact polynomial defect of the `a = 0` Jacobian doubling formulas. -/
theorem doubling_defect {R : Type*} [CommRing R] (b X Y Z : R) :
    let M : R := 3 * X ^ 2
    let S : R := 4 * X * Y ^ 2
    let T : R := 8 * Y ^ 4
    let X3 : R := M ^ 2 - 2 * S
    let Y3 : R := M * (S - X3) - T
    let Z3 : R := 2 * Y * Z
    Y3 ^ 2 - (X3 ^ 3 + b * Z3 ^ 6) = 64 * Y ^ 6 * (Y ^ 2 - (X ^ 3 + b * Z ^ 6)) := by
  dsimp only
  ring

/-- `ECDLP.R352J0.H1`: on `Y^2 = X^3 + b Z^6` (`a = 0`), the Jacobian doubling
formulas produce a point on the same curve. -/
theorem H1 {R : Type*} [CommRing R] (b X Y Z : R)
    (h : Y ^ 2 = X ^ 3 + b * Z ^ 6) :
    let M : R := 3 * X ^ 2
    let S : R := 4 * X * Y ^ 2
    let T : R := 8 * Y ^ 4
    let X3 : R := M ^ 2 - 2 * S
    let Y3 : R := M * (S - X3) - T
    let Z3 : R := 2 * Y * Z
    Y3 ^ 2 = X3 ^ 3 + b * Z3 ^ 6 := by
  dsimp only
  linear_combination (64 * Y ^ 6) * h

end R352J0
end ECDLP

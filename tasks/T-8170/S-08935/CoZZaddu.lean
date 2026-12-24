import Mathlib.Tactic

/-!
# T-8170 companion: Meloni 5M+2S Co-Z addition (`ZADDU`) curve preservation

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only,
no `native_decide`, `#` commands, or custom syntax) in namespace `ECDLP.R388J0`
proving `ECDLP.R388J0.H2`: for two Co-Z Jacobian points `(X1 : Y1 : Z)` and
`(X2 : Y2 : Z)` on `Y^2 = X^3 + b*Z^6`, with `u = X2 - X1`,
`W1 = X1*u^2`, `W2 = X2*u^2`, `A1 = Y1*u^3`, the Meloni `ZADDU` output

`X3 = (Y2 - Y1)^2 - W1 - W2`,
`Y3 = (Y2 - Y1)*(W1 - X3) - A1`,
`Z3 = Z*(X2 - X1)`

satisfies `Y3^2 = X3^3 + b*Z3^6`.
-/

namespace ECDLP.R388J0

/-- **T-8170 target theorem `ECDLP.R388J0.H2`**: Meloni Co-Z `ZADDU` output
satisfies the curve equation `Y3^2 = X3^3 + b*Z3^6`. -/
theorem H2 {R : Type*} [CommRing R] (b X1 Y1 X2 Y2 Z : R)
    (h1 : Y1 ^ 2 = X1 ^ 3 + b * Z ^ 6)
    (h2 : Y2 ^ 2 = X2 ^ 3 + b * Z ^ 6) :
    let u : R := X2 - X1
    let W1 : R := X1 * u ^ 2
    let W2 : R := X2 * u ^ 2
    let A1 : R := Y1 * u ^ 3
    let X3 : R := (Y2 - Y1) ^ 2 - W1 - W2
    let Y3 : R := (Y2 - Y1) * (W1 - X3) - A1
    let Z3 : R := Z * u
    Y3 ^ 2 = X3 ^ 3 + b * Z3 ^ 6 := by
  dsimp only
  linear_combination
    (-X1 ^ 6 + 3 * X1 ^ 5 * X2 - 9 * X1 ^ 3 * X2 ^ 3 + X1 ^ 3 * Y1 ^ 2
      - 2 * X1 ^ 3 * Y1 * Y2 + X1 ^ 3 * Z ^ 6 * b + 12 * X1 ^ 2 * X2 ^ 4
      - 3 * X1 ^ 2 * X2 * Y1 ^ 2 + 6 * X1 ^ 2 * X2 * Y1 * Y2
      - 3 * X1 ^ 2 * X2 * Z ^ 6 * b - 6 * X1 * X2 ^ 5
      + 3 * X1 * X2 ^ 2 * Y1 ^ 2 - 6 * X1 * X2 ^ 2 * Y1 * Y2
      + 3 * X1 * X2 ^ 2 * Z ^ 6 * b + X2 ^ 6 - X2 ^ 3 * Y1 ^ 2
      + 2 * X2 ^ 3 * Y1 * Y2 - X2 ^ 3 * Z ^ 6 * b) * h1
    + (X1 ^ 6 - 6 * X1 ^ 5 * X2 + 12 * X1 ^ 4 * X2 ^ 2
      - 9 * X1 ^ 3 * X2 ^ 3 + 2 * X1 ^ 3 * Y1 * Y2 - X1 ^ 3 * Y2 ^ 2
      - X1 ^ 3 * Z ^ 6 * b - 6 * X1 ^ 2 * X2 * Y1 * Y2
      + 3 * X1 ^ 2 * X2 * Y2 ^ 2 + 3 * X1 ^ 2 * X2 * Z ^ 6 * b
      + 3 * X1 * X2 ^ 5 + 6 * X1 * X2 ^ 2 * Y1 * Y2
      - 3 * X1 * X2 ^ 2 * Y2 ^ 2 - 3 * X1 * X2 ^ 2 * Z ^ 6 * b
      - X2 ^ 6 - 2 * X2 ^ 3 * Y1 * Y2 + X2 ^ 3 * Y2 ^ 2
      + X2 ^ 3 * Z ^ 6 * b) * h2

end ECDLP.R388J0

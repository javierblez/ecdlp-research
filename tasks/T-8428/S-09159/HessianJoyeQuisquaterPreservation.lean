import Mathlib.Tactic

/-!
# T-8428 companion: Joye–Quisquater projective Hessian addition preservation

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only,
no `native_decide`, `#` commands, or custom syntax) in namespace `ECDLP.R371`
proving `ECDLP.R371.H1`: whenever two integer triples lie on
`H_d : X^3 + Y^3 + Z^3 = 3 d X Y Z`, the Joye–Quisquater addition triple
`(Y1^2 X2 Z2 - Y2^2 X1 Z1, X1^2 Y2 Z2 - X2^2 Y1 Z1,
 Z1^2 X2 Y2 - Z2^2 X1 Y1)` lies on the same Hessian curve.
-/

namespace ECDLP.R371

/-- **T-8428 target theorem `ECDLP.R371.H1`**: Joye–Quisquater projective
Hessian addition preserves the Hessian cubic equation. -/
theorem H1 (d X1 Y1 Z1 X2 Y2 Z2 : ℤ)
    (h1 : X1 ^ 3 + Y1 ^ 3 + Z1 ^ 3 = 3 * d * X1 * Y1 * Z1)
    (h2 : X2 ^ 3 + Y2 ^ 3 + Z2 ^ 3 = 3 * d * X2 * Y2 * Z2) :
    let X3 : ℤ := Y1 ^ 2 * X2 * Z2 - Y2 ^ 2 * X1 * Z1
    let Y3 : ℤ := X1 ^ 2 * Y2 * Z2 - X2 ^ 2 * Y1 * Z1
    let Z3 : ℤ := Z1 ^ 2 * X2 * Y2 - Z2 ^ 2 * X1 * Y1
    X3 ^ 3 + Y3 ^ 3 + Z3 ^ 3 = 3 * d * X3 * Y3 * Z3 := by
  intro X3 Y3 Z3
  dsimp only [X3, Y3, Z3]
  linear_combination
    (X1 ^ 3 * Y2 ^ 3 * Z2 ^ 3
      - 3 * X1 * X2 ^ 2 * Y1 * Y2 ^ 2 * Z1 * Z2 ^ 2
      + 3 * X2 * Y1 ^ 3 * Y2 * Z2 ^ 4 * d
      + 3 * X2 * Y2 ^ 4 * Z1 ^ 3 * Z2 * d
      - Y1 ^ 3 * Y2 ^ 3 * Z2 ^ 3
      - Y1 ^ 3 * Z2 ^ 6
      - Y2 ^ 6 * Z1 ^ 3
      - Y2 ^ 3 * Z1 ^ 3 * Z2 ^ 3) * h1
    + (3 * X1 ^ 2 * X2 * Y1 ^ 2 * Y2 * Z1 ^ 2 * Z2
      - 3 * X1 * Y1 ^ 4 * Z1 * Z2 ^ 3 * d
      - 3 * X1 * Y1 * Y2 ^ 3 * Z1 ^ 4 * d
      - X2 ^ 3 * Y1 ^ 3 * Z1 ^ 3
      + Y1 ^ 6 * Z2 ^ 3
      + Y1 ^ 3 * Y2 ^ 3 * Z1 ^ 3
      + Y1 ^ 3 * Z1 ^ 3 * Z2 ^ 3
      + Y2 ^ 3 * Z1 ^ 6) * h2

end ECDLP.R371

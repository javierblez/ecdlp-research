import Mathlib.Tactic

/-!
# T-8429 companion: d-independent projective Hessian doubling preservation

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only,
no `native_decide`, `#` commands, or custom syntax) in namespace `ECDLP.R371`
proving `ECDLP.R371.H2`: for any integers `d, X, Y, Z` on the Hessian cubic
`X^3 + Y^3 + Z^3 = 3 d X Y Z`, the d-independent projective doubling map
`(Y(Z^3 - X^3), X(Y^3 - Z^3), Z(X^3 - Y^3))` remains on the same Hessian
cubic.
-/

namespace ECDLP.R371

/-- **T-8429 target theorem `ECDLP.R371.H2`**: d-independent projective
Hessian doubling preserves the Hessian cubic equation. -/
theorem H2 (d X Y Z : ℤ)
    (h : X ^ 3 + Y ^ 3 + Z ^ 3 = 3 * d * X * Y * Z) :
    let X2 : ℤ := Y * (Z ^ 3 - X ^ 3)
    let Y2 : ℤ := X * (Y ^ 3 - Z ^ 3)
    let Z2 : ℤ := Z * (X ^ 3 - Y ^ 3)
    X2 ^ 3 + Y2 ^ 3 + Z2 ^ 3 = 3 * d * X2 * Y2 * Z2 := by
  intro X2 Y2 Z2
  dsimp only [X2, Y2, Z2]
  linear_combination
    -((X - Y) * (X - Z) * (Y - Z)
      * (X ^ 2 + X * Y + Y ^ 2)
      * (X ^ 2 + X * Z + Z ^ 2)
      * (Y ^ 2 + Y * Z + Z ^ 2)) * h

end ECDLP.R371

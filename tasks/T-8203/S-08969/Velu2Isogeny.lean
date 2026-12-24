import Mathlib.Tactic

/-!
# T-8203 companion: Vélu 2-isogeny curve preservation

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only,
no `native_decide`, `#` commands, or custom syntax) in namespace `ECDLP.R358`
proving `ECDLP.R358.H1`: for any point `(x, y)` on the Montgomery-form curve
`E_{A, B} : y^2 = x^3 + A x^2 + B x`, setting `X = x^2 + A x + B` and
`Y = y*(x^2 - B)` gives
`Y^2 = x*X^3 - 2*A*x^2*X^2 + (A^2 - 4*B)*x^3*X`, certifying that
`phi(x,y) = (X/x, Y/x^2)` maps `E_{A,B} -> E_{-2A, A^2 - 4B}`.
-/

namespace ECDLP.R358

/-- **T-8203 target theorem `ECDLP.R358.H1`**: Vélu 2-isogeny curve
preservation identity. -/
theorem H1 {R : Type*} [CommRing R] (A B x y : R)
    (hE : y ^ 2 = x ^ 3 + A * x ^ 2 + B * x) :
    let X : R := x ^ 2 + A * x + B
    let Y : R := y * (x ^ 2 - B)
    Y ^ 2 = x * X ^ 3 - 2 * A * x ^ 2 * X ^ 2 + (A ^ 2 - 4 * B) * x ^ 3 * X := by
  dsimp only
  linear_combination (x ^ 2 - B) ^ 2 * hE

end ECDLP.R358

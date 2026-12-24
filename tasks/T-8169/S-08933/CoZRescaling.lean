import Mathlib.Tactic

/-!
# T-8169 companion: Co-Z Jacobian rescaling invariance for j = 0 curves

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only,
no `native_decide`, `#` commands, or custom syntax) in namespace `ECDLP.R388J0`
proving `ECDLP.R388J0.H1`: for two Co-Z Jacobian points `(X1 : Y1 : Z)` and
`(X2 : Y2 : Z)` on `Y^2 = X^3 + b*Z^6`, with `u = X2 - X1`, the updated Co-Z
representatives

`(W1 : A1 : Z3) = (X1*u^2 : Y1*u^3 : Z*u)`
and
`(W2 : A2 : Z3) = (X2*u^2 : Y2*u^3 : Z*u)`

satisfy `A1^2 = W1^3 + b*Z3^6` and `A2^2 = W2^3 + b*Z3^6`.
-/

namespace ECDLP.R388J0

/-- **T-8169 target theorem `ECDLP.R388J0.H1`**: Co-Z Jacobian rescaling
preserves the curve equation `Y^2 = X^3 + b*Z^6` for both points. -/
theorem H1 {R : Type*} [CommRing R] (b X1 Y1 X2 Y2 Z : R)
    (h1 : Y1 ^ 2 = X1 ^ 3 + b * Z ^ 6)
    (h2 : Y2 ^ 2 = X2 ^ 3 + b * Z ^ 6) :
    let u : R := X2 - X1
    let W1 : R := X1 * u ^ 2
    let A1 : R := Y1 * u ^ 3
    let W2 : R := X2 * u ^ 2
    let A2 : R := Y2 * u ^ 3
    let Z3 : R := Z * u
    A1 ^ 2 = W1 ^ 3 + b * Z3 ^ 6 ∧
    A2 ^ 2 = W2 ^ 3 + b * Z3 ^ 6 := by
  dsimp only
  constructor
  · linear_combination (X2 - X1) ^ 6 * h1
  · linear_combination (X2 - X1) ^ 6 * h2

end ECDLP.R388J0

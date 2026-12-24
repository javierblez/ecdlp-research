import Mathlib.Tactic

/-!
# T-8189 companion: explicit F_p(sqrt d) quadratic twist isomorphism

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only,
no `native_decide`, `#` commands, or custom syntax) in namespace `ECDLP.R357`
proving `ECDLP.R357.H2`: whenever `s^2 = d` and `y^2 = x^3 + a*x + b`, the
map `(x, y) -> (d*x, s^3*y)` lands on the quadratic twist
`E^d : Y^2 = X^3 + a*d^2*X + b*d^3`.
-/

namespace ECDLP.R357

/-- **T-8189 target theorem `ECDLP.R357.H2`**: the explicit quadratic-twist
map `(x, y) -> (d*x, s^3*y)` preserves the curve equation. -/
theorem H2 {R : Type*} [CommRing R] (a b d x y s : R)
    (hs : s ^ 2 = d) (hE : y ^ 2 = x ^ 3 + a * x + b) :
    (s ^ 3 * y) ^ 2 = (d * x) ^ 3 + a * d ^ 2 * (d * x) + b * d ^ 3 := by
  linear_combination d ^ 3 * hE + y ^ 2 * (s ^ 4 + s ^ 2 * d + d ^ 2) * hs

end ECDLP.R357

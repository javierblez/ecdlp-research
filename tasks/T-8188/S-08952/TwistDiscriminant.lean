import Mathlib.Tactic

/-!
# T-8188 companion: quadratic twist discriminant scaling and j-invariant invariance

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only,
no `native_decide`, `#` commands, or custom syntax) in namespace `ECDLP.R357`
proving `ECDLP.R357.H1`: for `Δ(a,b) = -16*(4*a^3 + 27*b^2)`,
`Δ(a*d^2, b*d^3) = d^6 * Δ(a,b)` and the cleared-denominator j-invariant
equality `4*(a*d^2)^3*(4*a^3+27*b^2) = 4*a^3*(4*(a*d^2)^3 + 27*(b*d^3)^2)`.
-/

namespace ECDLP.R357

/-- **T-8188 target theorem `ECDLP.R357.H1`**: quadratic twist discriminant
scaling and cleared-denominator j-invariant invariance. -/
theorem H1 {R : Type*} [CommRing R] (a b d : R) :
    -16 * (4 * (a * d ^ 2) ^ 3 + 27 * (b * d ^ 3) ^ 2) =
      d ^ 6 * (-16 * (4 * a ^ 3 + 27 * b ^ 2)) ∧
    4 * (a * d ^ 2) ^ 3 * (4 * a ^ 3 + 27 * b ^ 2) =
      4 * a ^ 3 * (4 * (a * d ^ 2) ^ 3 + 27 * (b * d ^ 3) ^ 2) := by
  constructor <;> ring

end ECDLP.R357

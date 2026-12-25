import Mathlib.Tactic

/-!
# Quartic sum square identity

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms
only, no `native_decide`, `#` commands, attributes, or custom syntax) in
namespace `ECDLP.QuarticSumSquare`.  Over any commutative ring proves
`x^4 + y^4 + (x+y)^4 = 2*(x^2 + x*y + y^2)^2`.
-/

namespace ECDLP.QuarticSumSquare

/-- Quartic sum square identity over any commutative ring. -/
theorem quartic_sum_square {R : Type*} [CommRing R] (x y : R) :
    x ^ 4 + y ^ 4 + (x + y) ^ 4 =
      2 * (x ^ 2 + x * y + y ^ 2) ^ 2 := by
  ring

/-- Packaged target statement. -/
theorem H {R : Type*} [CommRing R] :
    ∀ x y : R,
      x ^ 4 + y ^ 4 + (x + y) ^ 4 =
        2 * (x ^ 2 + x * y + y ^ 2) ^ 2 :=
  quartic_sum_square

end ECDLP.QuarticSumSquare

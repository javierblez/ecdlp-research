import Mathlib.Tactic

/-!
# Three-variable square of sum of squares identity

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms
only, no `native_decide`, `#` commands, attributes, or custom syntax) in
namespace `ECDLP.ThreeSquareSquare`.  Over any commutative ring proves
`(x^2 + y^2 + z^2)^2 = (x^2 + y^2 - z^2)^2 + (2*x*z)^2 + (2*y*z)^2`.
-/

namespace ECDLP.ThreeSquareSquare

theorem three_square_square {R : Type*} [CommRing R] (x y z : R) :
    (x ^ 2 + y ^ 2 + z ^ 2) ^ 2 =
      (x ^ 2 + y ^ 2 - z ^ 2) ^ 2 + (2 * x * z) ^ 2 + (2 * y * z) ^ 2 := by
  ring

theorem H {R : Type*} [CommRing R] :
    ∀ x y z : R,
      (x ^ 2 + y ^ 2 + z ^ 2) ^ 2 =
        (x ^ 2 + y ^ 2 - z ^ 2) ^ 2 + (2 * x * z) ^ 2 + (2 * y * z) ^ 2 :=
  three_square_square

end ECDLP.ThreeSquareSquare

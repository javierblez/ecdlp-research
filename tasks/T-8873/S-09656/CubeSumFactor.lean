import Mathlib.Tactic

/-!
# Three-variable cube-of-sum factorization

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms
only, no `native_decide`, `#` commands, attributes, or custom syntax) in
namespace `ECDLP.CubeSumFactor`.  Over any commutative ring proves
`(x+y+z)^3 - x^3 - y^3 - z^3 = 3*(x+y)*(y+z)*(z+x)`.
-/

namespace ECDLP.CubeSumFactor

/-- Cube-of-sum factorization over any commutative ring. -/
theorem cube_sum_factor {R : Type*} [CommRing R] (x y z : R) :
    (x + y + z) ^ 3 - x ^ 3 - y ^ 3 - z ^ 3 =
      3 * (x + y) * (y + z) * (z + x) := by
  ring

/-- Packaged target statement. -/
theorem H {R : Type*} [CommRing R] :
    ∀ x y z : R,
      (x + y + z) ^ 3 - x ^ 3 - y ^ 3 - z ^ 3 =
        3 * (x + y) * (y + z) * (z + x) :=
  cube_sum_factor

end ECDLP.CubeSumFactor

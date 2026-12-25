import Mathlib.Tactic

/-!
# Octavic cyclotomic factorization

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms
only, no `native_decide`, `#` commands, attributes, or custom syntax) in
namespace `ECDLP.OctavicCyclotomicFactor`.  Over any commutative ring proves
`x^8 + x^4 + 1 = (x^2 + x + 1)*(x^2 - x + 1)*(x^4 - x^2 + 1)`.
-/

namespace ECDLP.OctavicCyclotomicFactor

theorem octavic_cyclotomic_factor {R : Type*} [CommRing R] (x : R) :
    x ^ 8 + x ^ 4 + 1 =
      (x ^ 2 + x + 1) * (x ^ 2 - x + 1) * (x ^ 4 - x ^ 2 + 1) := by
  ring

theorem H {R : Type*} [CommRing R] :
    ∀ x : R,
      x ^ 8 + x ^ 4 + 1 =
        (x ^ 2 + x + 1) * (x ^ 2 - x + 1) * (x ^ 4 - x ^ 2 + 1) :=
  octavic_cyclotomic_factor

end ECDLP.OctavicCyclotomicFactor

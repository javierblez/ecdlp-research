import Mathlib.Tactic

/-!
# Sum of sixth powers factorization

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms
only, no `native_decide`, `#` commands, attributes, or custom syntax) in
namespace `ECDLP.SixthPowerSumFactor`.  Over any commutative ring proves
`a^6 + b^6 = (a^2 + b^2) * (a^4 - a^2*b^2 + b^4)`.
-/

namespace ECDLP.SixthPowerSumFactor

/-- Sum of sixth powers factorization over any commutative ring. -/
theorem sixth_power_sum_factor {R : Type*} [CommRing R] (a b : R) :
    a ^ 6 + b ^ 6 =
      (a ^ 2 + b ^ 2) * (a ^ 4 - a ^ 2 * b ^ 2 + b ^ 4) := by
  ring

/-- Packaged target statement. -/
theorem H {R : Type*} [CommRing R] :
    ∀ a b : R,
      a ^ 6 + b ^ 6 = (a ^ 2 + b ^ 2) * (a ^ 4 - a ^ 2 * b ^ 2 + b ^ 4) :=
  sixth_power_sum_factor

end ECDLP.SixthPowerSumFactor

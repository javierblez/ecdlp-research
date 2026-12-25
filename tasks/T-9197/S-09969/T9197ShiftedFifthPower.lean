import Mathlib.Tactic

/-!
# T-9197: Shifted Fifth-Power Difference Identity over Commutative Rings

Standalone zero-sorry Lean 4 + Mathlib formalization proving
`(x + y)^5 - (x - y)^5 = 2 * y * (5*x^4 + 10*x^2*y^2 + y^4)` over any commutative ring `R`.
-/

namespace ECDLP.T9197

/-- Main theorem: shifted fifth-power difference identity over any commutative ring `R`. -/
theorem shifted_fifth_power_diff {R : Type*} [CommRing R] (x y : R) :
    (x + y) ^ 5 - (x - y) ^ 5 = 2 * y * (5 * x ^ 4 + 10 * x ^ 2 * y ^ 2 + y ^ 4) := by
  ring

/-- Companion sum identity: `(x + y)^5 + (x - y)^5 = 2 * x * (x^4 + 10*x^2*y^2 + 5*y^4)`. -/
theorem shifted_fifth_power_sum {R : Type*} [CommRing R] (x y : R) :
    (x + y) ^ 5 + (x - y) ^ 5 = 2 * x * (x ^ 4 + 10 * x ^ 2 * y ^ 2 + 5 * y ^ 4) := by
  ring

/-- Sign symmetries: even in `x`, odd in `y`. -/
theorem shifted_fifth_power_diff_symmetry {R : Type*} [CommRing R] (x y : R) :
    (-x + y) ^ 5 - (-x - y) ^ 5 = (x + y) ^ 5 - (x - y) ^ 5 ∧
    (x + -y) ^ 5 - (x - -y) ^ 5 = -((x + y) ^ 5 - (x - y) ^ 5) := by
  exact ⟨by ring, by ring⟩

end ECDLP.T9197

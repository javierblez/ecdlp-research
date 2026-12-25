import Mathlib.Tactic

/-!
# T-9198: Shifted Fifth-Power Sum Identity over Commutative Rings

Standalone zero-sorry Lean 4 + Mathlib formalization proving
`(x + y)^5 + (x - y)^5 = 2 * x * (x^4 + 10*x^2*y^2 + 5*y^4)` over any commutative ring `R`.
-/

namespace ECDLP.T9198

/-- Main theorem: shifted fifth-power sum identity over any commutative ring `R`. -/
theorem shifted_fifth_power_sum {R : Type*} [CommRing R] (x y : R) :
    (x + y) ^ 5 + (x - y) ^ 5 = 2 * x * (x ^ 4 + 10 * x ^ 2 * y ^ 2 + 5 * y ^ 4) := by
  ring

/-- Companion difference identity: `(x + y)^5 - (x - y)^5 = 2 * y * (5*x^4 + 10*x^2*y^2 + y^4)`. -/
theorem shifted_fifth_power_diff {R : Type*} [CommRing R] (x y : R) :
    (x + y) ^ 5 - (x - y) ^ 5 = 2 * y * (5 * x ^ 4 + 10 * x ^ 2 * y ^ 2 + y ^ 4) := by
  ring

/-- Sign symmetries: odd in `x`, even in `y`. -/
theorem shifted_fifth_power_sum_symmetry {R : Type*} [CommRing R] (x y : R) :
    (-x + y) ^ 5 + (-x - y) ^ 5 = -((x + y) ^ 5 + (x - y) ^ 5) ∧
    (x + -y) ^ 5 + (x - -y) ^ 5 = (x + y) ^ 5 + (x - y) ^ 5 := by
  exact ⟨by ring, by ring⟩

end ECDLP.T9198

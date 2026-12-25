import Mathlib.Tactic

/-!
# T-9196: Shifted Fourth-Power Sum Identity over Commutative Rings

Standalone zero-sorry Lean 4 + Mathlib formalization proving
`(x + y)^4 + (x - y)^4 = 2 * (x^4 + 6*x^2*y^2 + y^4)` over any commutative ring `R`.
-/

namespace ECDLP.T9196

/-- Main theorem: shifted fourth-power sum identity over any commutative ring `R`. -/
theorem shifted_fourth_power_sum {R : Type*} [CommRing R] (x y : R) :
    (x + y) ^ 4 + (x - y) ^ 4 = 2 * (x ^ 4 + 6 * x ^ 2 * y ^ 2 + y ^ 4) := by
  ring

/-- Companion difference identity: `(x + y)^4 - (x - y)^4 = 8 * x * y * (x^2 + y^2)`. -/
theorem shifted_fourth_power_diff {R : Type*} [CommRing R] (x y : R) :
    (x + y) ^ 4 - (x - y) ^ 4 = 8 * x * y * (x ^ 2 + y ^ 2) := by
  ring

/-- Equivalent symmetric-polynomial form `2 * ((x^2 + y^2)^2 + 4 * x^2 * y^2)`. -/
theorem shifted_fourth_power_sum_symm_form {R : Type*} [CommRing R] (x y : R) :
    (x + y) ^ 4 + (x - y) ^ 4 = 2 * ((x ^ 2 + y ^ 2) ^ 2 + 4 * x ^ 2 * y ^ 2) := by
  ring

/-- Full dihedral invariance under `x ↔ y`, `x ↦ -x`, and `y ↦ -y`. -/
theorem shifted_fourth_power_sum_symmetry {R : Type*} [CommRing R] (x y : R) :
    (y + x) ^ 4 + (y - x) ^ 4 = (x + y) ^ 4 + (x - y) ^ 4 ∧
    (-x + y) ^ 4 + (-x - y) ^ 4 = (x + y) ^ 4 + (x - y) ^ 4 ∧
    (x + -y) ^ 4 + (x - -y) ^ 4 = (x + y) ^ 4 + (x - y) ^ 4 := by
  exact ⟨by ring, by ring, by ring⟩

end ECDLP.T9196

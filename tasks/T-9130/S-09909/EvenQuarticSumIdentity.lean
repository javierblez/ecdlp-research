import Mathlib.Tactic

/-!
# T-9130: Even Quartic Sum Identity over Commutative Rings

Standalone Lean 4 + Mathlib formalization over arbitrary `[CommRing R]` proving
`(x + y)^4 + (x - y)^4 = 2 * (x^4 + 6 * x^2 * y^2 + y^4)`
together with the odd quartic difference companion, sum-of-squares decomposition,
symmetry/sign invariances, and axis/diagonal specializations.

Pure algebraic ring identity; no named curves and no ECDLP security claim.
-/

namespace EvenQuarticSum

/-- Main identity for T-9130 over any commutative ring `R`. -/
theorem even_quartic_sum_identity {R : Type*} [CommRing R] (x y : R) :
    (x + y) ^ 4 + (x - y) ^ 4 = 2 * (x ^ 4 + 6 * x ^ 2 * y ^ 2 + y ^ 4) := by
  ring

/-- Odd quartic difference companion: `(x+y)^4 - (x-y)^4 = 8*x*y*(x^2+y^2)`. -/
theorem odd_quartic_diff_companion {R : Type*} [CommRing R] (x y : R) :
    (x + y) ^ 4 - (x - y) ^ 4 = 8 * x * y * (x ^ 2 + y ^ 2) := by
  ring

/-- Sum-of-squares decomposition: `x^4 + 6*x^2*y^2 + y^4 = (x^2 + y^2)^2 + (2*x*y)^2`. -/
theorem quartic_sum_of_squares_form {R : Type*} [CommRing R] (x y : R) :
    (x + y) ^ 4 + (x - y) ^ 4 = 2 * ((x ^ 2 + y ^ 2) ^ 2 + (2 * x * y) ^ 2) := by
  ring

/-- Alternative square completion: `(x^2 - y^2)^2 + 8*x^2*y^2 = x^4 + 6*x^2*y^2 + y^4`. -/
theorem quartic_diff_square_completion {R : Type*} [CommRing R] (x y : R) :
    x ^ 4 + 6 * x ^ 2 * y ^ 2 + y ^ 4 = (x ^ 2 - y ^ 2) ^ 2 + 8 * x ^ 2 * y ^ 2 := by
  ring

/-- Symmetry and sign-flip invariance in `(x, y)`. -/
theorem even_quartic_symm_invariance {R : Type*} [CommRing R] (x y : R) :
    ((y + x) ^ 4 + (y - x) ^ 4 = 2 * (x ^ 4 + 6 * x ^ 2 * y ^ 2 + y ^ 4)) ∧
    ((-x + y) ^ 4 + (-x - y) ^ 4 = 2 * (x ^ 4 + 6 * x ^ 2 * y ^ 2 + y ^ 4)) ∧
    ((x - y) ^ 4 + (x + y) ^ 4 = 2 * (x ^ 4 + 6 * x ^ 2 * y ^ 2 + y ^ 4)) := by
  exact ⟨by ring, by ring, by ring⟩

/-- Diagonal specialization (`y = x`): `(2*x)^4 = 16*x^4`. -/
theorem even_quartic_diagonal_spec {R : Type*} [CommRing R] (x : R) :
    (2 * x) ^ 4 + 0 ^ 4 = 16 * x ^ 4 := by
  have h := even_quartic_sum_identity x x
  linear_combination h

/-- Axis specialization (`y = 0`): `2 * x^4 = 2 * x^4`. -/
theorem even_quartic_axis_spec {R : Type*} [CommRing R] (x : R) :
    (x + 0) ^ 4 + (x - 0) ^ 4 = 2 * x ^ 4 := by
  have h := even_quartic_sum_identity x (0 : R)
  linear_combination h

end EvenQuarticSum

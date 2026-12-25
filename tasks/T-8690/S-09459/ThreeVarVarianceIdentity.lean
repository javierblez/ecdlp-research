import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic

/-!
# T-8690: Three-variable variance identity and square-sum form over commutative rings

Standalone Lean 4 + Mathlib formalization proving over any commutative ring `R`:
1. `3 * (x^2 + y^2 + z^2) - (x + y + z)^2 = (x - y)^2 + (y - z)^2 + (z - x)^2`
2. `(x + y + z)^2 + (x - y)^2 + (y - z)^2 + (z - x)^2 = 3 * (x^2 + y^2 + z^2)`
together with translation invariance, the integer Cauchy–Schwarz inequality
and equality characterization, and `ZMod n` specializations.
-/

namespace ECDLP.T8690

/-- Main theorem 1 (T-8690): three-variable variance identity over any `CommRing R`. -/
theorem three_var_variance_identity {R : Type*} [CommRing R] (x y z : R) :
    3 * (x ^ 2 + y ^ 2 + z ^ 2) - (x + y + z) ^ 2 =
      (x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2 := by
  ring

/-- Main theorem 2 (T-8690): equivalent square-sum form over any `CommRing R`. -/
theorem three_var_square_sum_identity {R : Type*} [CommRing R] (x y z : R) :
    (x + y + z) ^ 2 + (x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2 =
      3 * (x ^ 2 + y ^ 2 + z ^ 2) := by
  ring

/-- Pairwise difference-of-squares form of the three-variable variance. -/
theorem three_var_variance_twice_form {R : Type*} [CommRing R] (x y z : R) :
    2 * (x ^ 2 + y ^ 2 + z ^ 2 - x * y - y * z - z * x) =
      (x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2 := by
  ring

/-- Translation invariance of the three-variable variance expression. -/
theorem three_var_variance_shift {R : Type*} [CommRing R] (x y z c : R) :
    3 * ((x + c) ^ 2 + (y + c) ^ 2 + (z + c) ^ 2) - ((x + c) + (y + c) + (z + c)) ^ 2 =
      3 * (x ^ 2 + y ^ 2 + z ^ 2) - (x + y + z) ^ 2 := by
  ring

/-- Over `ℤ`, `(x + y + z)^2 ≤ 3 * (x^2 + y^2 + z^2)` as a direct corollary. -/
theorem three_var_cauchy_schwarz_int (x y z : ℤ) :
    (x + y + z) ^ 2 ≤ 3 * (x ^ 2 + y ^ 2 + z ^ 2) := by
  have h := three_var_variance_identity x y z
  nlinarith [sq_nonneg (x - y), sq_nonneg (y - z), sq_nonneg (z - x)]

/-- Over `ℤ`, equality `3 * (x^2 + y^2 + z^2) = (x + y + z)^2` holds iff `x = y ∧ y = z`. -/
theorem three_var_equality_iff_int (x y z : ℤ) :
    3 * (x ^ 2 + y ^ 2 + z ^ 2) = (x + y + z) ^ 2 ↔ x = y ∧ y = z := by
  constructor
  · intro heq
    have h := three_var_variance_identity x y z
    have hsum : (x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2 = 0 := by linarith
    have hxy : x - y = 0 := by nlinarith [sq_nonneg (x - y), sq_nonneg (y - z), sq_nonneg (z - x)]
    have hyz : y - z = 0 := by nlinarith [sq_nonneg (x - y), sq_nonneg (y - z), sq_nonneg (z - x)]
    exact ⟨sub_eq_zero.mp hxy, sub_eq_zero.mp hyz⟩
  · rintro ⟨rfl, rfl⟩
    ring

/-- Modular specialization of the variance identity over `ZMod n`. -/
theorem three_var_variance_zmod (n : ℕ) (x y z : ZMod n) :
    3 * (x ^ 2 + y ^ 2 + z ^ 2) - (x + y + z) ^ 2 =
      (x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2 := by
  exact three_var_variance_identity x y z

/-- Modular specialization of the square-sum form over `ZMod n`. -/
theorem three_var_square_sum_zmod (n : ℕ) (x y z : ZMod n) :
    (x + y + z) ^ 2 + (x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2 =
      3 * (x ^ 2 + y ^ 2 + z ^ 2) := by
  exact three_var_square_sum_identity x y z

end ECDLP.T8690

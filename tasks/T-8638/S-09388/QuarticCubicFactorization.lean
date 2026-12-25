import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

namespace ECDLP
namespace QuarticCubicFactorization

/-- Sophie Germain quartic factorization over any commutative ring. -/
theorem sophie_germain_quartic {R : Type*} [CommRing R] (a b : R) :
    a ^ 4 + 4 * b ^ 4 =
      (a ^ 2 - 2 * a * b + 2 * b ^ 2) * (a ^ 2 + 2 * a * b + 2 * b ^ 2) := by
  ring

/-- Sum-of-two-squares form of the Sophie Germain quartic factorization. -/
theorem sophie_germain_sum_of_squares {R : Type*} [CommRing R] (a b : R) :
    a ^ 4 + 4 * b ^ 4 = ((a - b) ^ 2 + b ^ 2) * ((a + b) ^ 2 + b ^ 2) := by
  ring

/-- Difference-of-squares derivation intermediate form:
    a^4 + 4 b^4 = (a^2 + 2 b^2)^2 - (2 a b)^2. -/
theorem sophie_germain_diff_of_squares {R : Type*} [CommRing R] (a b : R) :
    a ^ 4 + 4 * b ^ 4 = (a ^ 2 + 2 * b ^ 2) ^ 2 - (2 * a * b) ^ 2 := by
  ring

/-- Over the integers, whenever `a >= 2` and `b >= 1`, both Sophie Germain
    factors are strictly greater than `1`. -/
theorem sophie_germain_int_factors_gt_one (a b : Int) (ha : 2 <= a) (hb : 1 <= b) :
    1 < a ^ 2 - 2 * a * b + 2 * b ^ 2 ∧ 1 < a ^ 2 + 2 * a * b + 2 * b ^ 2 := by
  have h1 : a ^ 2 - 2 * a * b + 2 * b ^ 2 = (a - b) ^ 2 + b ^ 2 := by ring
  have h2 : a ^ 2 + 2 * a * b + 2 * b ^ 2 = (a + b) ^ 2 + b ^ 2 := by ring
  constructor
  · rw [h1]
    by_cases hb1 : b = 1
    · subst hb1
      nlinarith
    · have hb2 : 2 <= b := by omega
      nlinarith
  · rw [h2]
    nlinarith

/-- Cyclic cubic factorization over any commutative ring. -/
theorem cyclic_cubic_sum {R : Type*} [CommRing R] (x y z : R) :
    (x + y + z) ^ 3 = x ^ 3 + y ^ 3 + z ^ 3 + 3 * (x + y) * (y + z) * (z + x) := by
  ring

/-- Equivalent difference form of the cyclic cubic factorization. -/
theorem cyclic_cubic_diff {R : Type*} [CommRing R] (x y z : R) :
    (x + y + z) ^ 3 - (x ^ 3 + y ^ 3 + z ^ 3) = 3 * (x + y) * (y + z) * (z + x) := by
  ring

/-- Corollary: if `x + y + z = 0` in a commutative ring, then
    `x^3 + y^3 + z^3 = 3*x*y*z`. -/
theorem cyclic_cubic_zero_sum {R : Type*} [CommRing R] {x y z : R}
    (h : x + y + z = 0) :
    x ^ 3 + y ^ 3 + z ^ 3 = 3 * x * y * z := by
  have hmain := cyclic_cubic_sum x y z
  linear_combination -hmain + ((x + y + z) ^ 2 - 3 * (x * y + y * z + z * x)) * h

/-- Corollary: if any pairwise sum `x + y`, `y + z`, or `z + x` vanishes, then
    `(x + y + z)^3 = x^3 + y^3 + z^3`. -/
theorem cyclic_cubic_pair_cancel {R : Type*} [CommRing R] {x y z : R}
    (h : x + y = 0 ∨ y + z = 0 ∨ z + x = 0) :
    (x + y + z) ^ 3 = x ^ 3 + y ^ 3 + z ^ 3 := by
  have hmain := cyclic_cubic_sum x y z
  rcases h with hxy | hyz | hzx
  · linear_combination hmain + 3 * (y + z) * (z + x) * hxy
  · linear_combination hmain + 3 * (x + y) * (z + x) * hyz
  · linear_combination hmain + 3 * (x + y) * (y + z) * hzx

end QuarticCubicFactorization
end ECDLP

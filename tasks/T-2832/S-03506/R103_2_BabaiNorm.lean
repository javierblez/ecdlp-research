import Mathlib

namespace T0104_R103_2

/-- Babai nearest-plane coordinate bound for 2D GLV scalar decomposition:
if fractional rounding errors satisfy `|e1| ≤ 1/2` and `|e2| ≤ 1/2`,
then `|e1 * a + e2 * b| ≤ (|a| + |b|) / 2`. -/
theorem glv_babai_l1_bound (e1 e2 a b : ℚ)
    (h1 : |e1| ≤ 1 / 2) (h2 : |e2| ≤ 1 / 2) :
    |e1 * a + e2 * b| ≤ (|a| + |b|) / 2 := by
  have ht : |e1 * a + e2 * b| ≤ |e1 * a| + |e2 * b| := abs_add_le (e1 * a) (e2 * b)
  rw [abs_mul, abs_mul] at ht
  have ha : |e1| * |a| ≤ (1 / 2) * |a| := mul_le_mul_of_nonneg_right h1 (abs_nonneg a)
  have hb : |e2| * |b| ≤ (1 / 2) * |b| := mul_le_mul_of_nonneg_right h2 (abs_nonneg b)
  linarith

/-- Consequent 2D Euclidean norm bound for Babai-rounded GLV components `(k1, k2)`:
if `|k1| ≤ M1` and `|k2| ≤ M2`, then `k1² + k2² ≤ M1² + M2²`. -/
theorem glv_babai_sq_norm (k1 k2 M1 M2 : ℚ)
    (h1 : |k1| ≤ M1) (h2 : |k2| ≤ M2) :
    k1 ^ 2 + k2 ^ 2 ≤ M1 ^ 2 + M2 ^ 2 := by
  have s1 : k1 ^ 2 ≤ M1 ^ 2 := by
    have := mul_self_le_mul_self (abs_nonneg k1) h1
    simpa [sq, abs_mul_abs_self] using this
  have s2 : k2 ^ 2 ≤ M2 ^ 2 := by
    have := mul_self_le_mul_self (abs_nonneg k2) h2
    simpa [sq, abs_mul_abs_self] using this
  linarith

end T0104_R103_2

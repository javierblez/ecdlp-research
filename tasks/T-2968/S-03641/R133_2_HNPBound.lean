import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# R133.2: HNP Short Target Vector Squared-Norm Upper Bound
If `k1^2 <= B^2`, `k2^2 <= B^2`, and `alpha^2 <= q^2`, then the scaled Kannan target vector
`w = (q*k1, q*k2, alpha*B, q*B)` has squared Euclidean norm bounded by `4 * q^2 * B^2`.
-/

theorem hnp_target_norm_bound
    (q B alpha k1 k2 : ℤ)
    (hk1 : k1 ^ 2 ≤ B ^ 2)
    (hk2 : k2 ^ 2 ≤ B ^ 2)
    (ha : alpha ^ 2 ≤ q ^ 2) :
    (q * k1) ^ 2 + (q * k2) ^ 2 + (alpha * B) ^ 2 + (q * B) ^ 2 ≤ 4 * q ^ 2 * B ^ 2 := by
  have hq : 0 ≤ q ^ 2 := sq_nonneg q
  have hB : 0 ≤ B ^ 2 := sq_nonneg B
  have h1 : (q * k1) ^ 2 ≤ q ^ 2 * B ^ 2 := by
    have heq : (q * k1) ^ 2 = q ^ 2 * k1 ^ 2 := by ring
    rw [heq]
    exact mul_le_mul_of_nonneg_left hk1 hq
  have h2 : (q * k2) ^ 2 ≤ q ^ 2 * B ^ 2 := by
    have heq : (q * k2) ^ 2 = q ^ 2 * k2 ^ 2 := by ring
    rw [heq]
    exact mul_le_mul_of_nonneg_left hk2 hq
  have h3 : (alpha * B) ^ 2 ≤ q ^ 2 * B ^ 2 := by
    have heq : (alpha * B) ^ 2 = alpha ^ 2 * B ^ 2 := by ring
    rw [heq]
    exact mul_le_mul_of_nonneg_right ha hB
  have h4 : (q * B) ^ 2 = q ^ 2 * B ^ 2 := by ring
  linarith

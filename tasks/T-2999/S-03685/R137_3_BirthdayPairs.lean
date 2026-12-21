import Mathlib.Tactic.Linarith

/-!
# R137.3: Quadratic Birthday Collision-Pair Scaling
For any `k : ℕ`, doubling the number of sampled points from `k` to `2 * k` at least quadruples
the number of ordered distinct pairs: `4 * (k * (k - 1)) <= (2 * k) * (2 * k - 1)`.
-/

theorem birthday_collision_pair_scaling (k : ℕ) :
    4 * (k * (k - 1)) ≤ (2 * k) * (2 * k - 1) := by
  cases k with
  | zero => simp
  | succ m =>
    have h1 : m + 1 - 1 = m := by omega
    have h2 : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
    rw [h1, h2]
    nlinarith

import Mathlib.Tactic.Linarith

/-!
# R155.1: Hasse-Weil Quadratic Interval Bounds
Over `ℤ`, if `t^2 <= 4 * p` and `N = p + 1 - t`, then `(N - (p + 1))^2 <= 4 * p`
and `0 <= 4 * p - t^2`.
-/

theorem hasse_order_square_bounds (p t N : ℤ)
    (hH : t ^ 2 ≤ 4 * p) (hN : N = p + 1 - t) :
    (N - (p + 1)) ^ 2 ≤ 4 * p ∧ 0 ≤ 4 * p - t ^ 2 := by
  constructor
  · rw [hN]
    nlinarith
  · linarith

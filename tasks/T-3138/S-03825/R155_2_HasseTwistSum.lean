import Mathlib.Tactic.Linarith

/-!
# R155.2: Hasse-Weil Extension-Order Bounds (p - 1)^2 <= #E(F_p)*#E'(F_p) <= (p + 1)^2
Over `ℤ`, if `t^2 <= 4 * p`, `N1 = p + 1 - t`, and `N2 = p + 1 + t`, then
`(p - 1)^2 <= N1 * N2` and `N1 * N2 <= (p + 1)^2`.
-/

theorem hasse_twist_order_bounds (p t N1 N2 : ℤ)
    (hH : t ^ 2 ≤ 4 * p) (h1 : N1 = p + 1 - t) (h2 : N2 = p + 1 + t) :
    (p - 1) ^ 2 ≤ N1 * N2 ∧ N1 * N2 ≤ (p + 1) ^ 2 := by
  rw [h1, h2]
  constructor
  · nlinarith
  · nlinarith [sq_nonneg t]

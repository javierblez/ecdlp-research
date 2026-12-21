import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# R162_j0.2: Quadratic-Twist Complementary Order Sum & Hasse Preservation
Over `ℤ`, `(p + 1 - t) + (p + 1 + t) = 2 * p + 2` and `t^2 ≤ 4 * p → (-t)^2 ≤ 4 * p`.
-/

theorem j0_twist_order_complement (p t : ℤ) :
    ((p + 1 - t) + (p + 1 + t) = 2 * p + 2) ∧
    (t ^ 2 ≤ 4 * p → (-t) ^ 2 ≤ 4 * p) := by
  constructor
  · ring
  · intro h
    have heq : (-t) ^ 2 = t ^ 2 := by ring
    linarith

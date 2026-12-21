import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# R172.3: Parallel m-Processor Collision Speedup Bound
Over `ℤ`, if `n ≤ (m * t)^2`, then `n ≤ m^2 * t^2`.
-/

theorem parallel_collision_speedup_bound (n m t : ℤ) (h : n ≤ (m * t) ^ 2) :
    n ≤ m ^ 2 * t ^ 2 := by
  have heq : (m * t) ^ 2 = m ^ 2 * t ^ 2 := by ring
  linarith

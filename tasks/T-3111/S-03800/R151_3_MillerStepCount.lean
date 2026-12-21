import Mathlib.Tactic.Ring

/-!
# R151.3: Binary Miller-Loop Doubling Step Recurrence
For every bit depth `k : ℕ`, `2 ^ (k + 1) = 2 * 2 ^ k`.
-/

theorem miller_binary_step_bound (k : ℕ) :
    2 ^ (k + 1) = 2 * 2 ^ k := by
  ring

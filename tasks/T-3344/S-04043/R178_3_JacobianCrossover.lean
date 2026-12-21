import Mathlib.Tactic.Linarith

/-!
# R178.3: Jacobian Index-Calculus Quadratic & Exponential Dimension Crossover
Proves that for all `g ≥ 1`, `2 * g ≤ g * (g + 1)` (quadratic factor-base
relation growth), and for all `k ≥ 1`, `2 * (k + 1) ≤ 2 ^ (k + 1)` (exponential
vs linear genus crossover in GHS Jacobian index calculus).
-/

theorem jacobian_dim_crossover (g k : ℕ) :
    (1 ≤ g → 2 * g ≤ g * (g + 1)) ∧ (1 ≤ k → 2 * (k + 1) ≤ 2 ^ (k + 1)) := by
  constructor
  · intro hg
    have h1 : g * 2 ≤ g * (g + 1) := Nat.mul_le_mul_left g (by omega)
    linarith
  · intro hk
    induction k with
    | zero => omega
    | succ m ih =>
      cases m with
      | zero => norm_num
      | succ n =>
        have hih := ih (by omega)
        have hpow : 2 ^ (n + 1 + 1 + 1) = 2 ^ (n + 1 + 1) + 2 ^ (n + 1 + 1) := by
          rw [pow_succ, Nat.mul_two]
        omega

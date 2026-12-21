import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# R139.3: Index-Calculus Relation-vs-Linear-Algebra Balance & AM-GM Bound
When relation collection cost `B * S` balances sparse linear-algebra cost `B^2` (`B * S = B^2`),
total cost is `2 * B^2`, and for all `B, S : ℕ`, `2 * (B * S) <= B^2 + S^2`.
-/

theorem index_calc_fb_balance_bound (B S : ℕ) :
    (B * S = B ^ 2 → B * S + B ^ 2 = 2 * B ^ 2) ∧
    2 * (B * S) ≤ B ^ 2 + S ^ 2 := by
  constructor
  · intro h; rw [h]; omega
  · zify
    have hsq : 0 ≤ ((B : ℤ) - (S : ℤ)) ^ 2 := sq_nonneg ((B : ℤ) - (S : ℤ))
    nlinarith

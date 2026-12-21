import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# R144.2: BSGS Space-Time Trade-Off Optimality 4*n <= (m + q)^2
For any positive search space `n <= m * q`, total baby + giant steps `m + q`
satisfies `4 * n <= (m + q)^2`, proving `m = ceil(sqrt(n))` is optimal.
-/

theorem bsgs_spacetime_optimality (n m q : ℕ) (hnm : n ≤ m * q) :
    4 * n ≤ (m + q) ^ 2 := by
  zify at hnm ⊢
  nlinarith [sq_nonneg ((m : ℤ) - (q : ℤ))]

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# R145.2: Pollard Kangaroo Interval & Mean-Jump Optimality Bounds
For any interval `[a, b]` with `k = dT - dW`, `a <= k <= b` implies
`a + dW <= dT <= b + dW`, and for any width `W <= s * t`, `4 * W <= (s + t)^2`.
-/

theorem kangaroo_interval_and_jump_bounds (a b k dT dW : ℤ) (W s t : ℕ)
    (hak : a ≤ k) (hkb : k ≤ b) (hdiff : k = dT - dW) (hW : W ≤ s * t) :
    (a + dW ≤ dT ∧ dT ≤ b + dW) ∧ (4 * W ≤ (s + t) ^ 2) := by
  constructor
  · constructor <;> linarith
  · zify at hW ⊢
    nlinarith [sq_nonneg ((s : ℤ) - (t : ℤ))]

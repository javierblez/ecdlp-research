-- Lean 4 proof of ECDLP.R1100.H3 — Advice-vs-Online-Time Separation
-- Zero sorry, standard axioms only.
--
-- Under the preprocessing hypothesis `r ≤ S * T ^ 2`:
--   (a) any online speedup `k * T ^ 2 ≤ r` with `T > 0` forces advice size `S ≥ k`;
--   (b) any advice bound `S ≤ k` forces `k * T ^ 2 ≥ r`.
--
-- Both clauses follow by elementary cancellation/monotonicity of multiplication:
--   (a) k*T^2 ≤ r ≤ S*T^2, and cancelling the positive factor T ^ 2 yields k ≤ S.
--   (b) S ≤ k implies S * T ^ 2 ≤ k * T ^ 2, and r ≤ S * T ^ 2 yields r ≤ k * T ^ 2.

import Mathlib.Tactic
open Nat

-- Clause (a): online speedup forces a lower bound on the advice size.
theorem H3_advice_lower_bound {S T k r : ℕ} (h : r ≤ S * T ^ 2) (hk : k * T ^ 2 ≤ r) (hT : 0 < T) : k ≤ S := by
  have h₁ : k * T ^ 2 ≤ S * T ^ 2 := by
    exact Nat.le_trans hk h
  -- T > 0 implies T ^ 2 > 0, so we may cancel the positive factor T ^ 2.
  have h₂ : 0 < T ^ 2 := by
    rw [Nat.pow_two]
    exact Nat.mul_pos hT hT
  exact Nat.le_of_mul_le_mul_right h₁ h₂

-- Clause (b): an advice bound forces a lower bound on the online time.
theorem H3_online_time_lower_bound {S T k r : ℕ} (h : r ≤ S * T ^ 2) (hk : S ≤ k) : k * T ^ 2 ≥ r := by
  have h₁ : S * T ^ 2 ≤ k * T ^ 2 := by
    nlinarith
  have h₂ : r ≤ k * T ^ 2 := by
    linarith
  -- `r ≤ k * T ^ 2` is exactly `k * T ^ 2 ≥ r`.
  exact h₂

-- Combined statement of ECDLP.R1100.H3.
theorem ECDLP_R1100_H3 (S T k r : ℕ) (h : r ≤ S * T ^ 2) :
    (k * T ^ 2 ≤ r → 0 < T → k ≤ S) ∧
    (S ≤ k → k * T ^ 2 ≥ r) := by
  constructor
  · -- clause (a)
    intro hk hT
    exact H3_advice_lower_bound h hk hT
  · -- clause (b)
    intro hk
    exact H3_online_time_lower_bound h hk

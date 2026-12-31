import Mathlib

/-- Prove the Multi-Guess Amplification Barrier (ECDLP.R1106.H3):
For any generic algorithm making q group queries and outputting M candidate guesses with total work W = q + M,
q(q-1) + 2M ≥ r ⟹ W(W + 1) ≥ r and (2W + 1)² ≥ 4r + 1. -/

theorem ECDLP_R1106_H3 (q M r : ℕ) (h : q * (q - 1) + 2 * M ≥ r) :
    (q + M) * (q + M + 1) ≥ r ∧ (2 * (q + M) + 1) ^ 2 ≥ 4 * r + 1 := by
  have h₁ : (q + M) * (q + M + 1) ≥ r := by
    have h₂ : q * (q - 1) + 2 * M ≥ r := h
    have h₃ : (q + M) * (q + M + 1) ≥ q * (q - 1) + 2 * M := by
      have h₄ : q * (q - 1) + 2 * M ≤ (q + M) * (q + M + 1) := by
        have h₅ : q * (q - 1) ≤ q * q := by
          have h₅₁ : q - 1 ≤ q := by
            apply Nat.sub_le
          exact Nat.mul_le_mul_left q h₅₁
        have h₆ : 2 * M ≤ 2 * q * M + M * M + M := by
          have h₆₁ : 0 ≤ q * M := by positivity
          have h₆₂ : 0 ≤ M * M := by positivity
          have h₆₃ : 0 ≤ q := by positivity
          have h₆₄ : 0 ≤ M := by positivity
          nlinarith
        have h₇ : q * (q - 1) + 2 * M ≤ q * q + (2 * q * M + M * M + M) := by
          omega
        have h₈ : (q + M) * (q + M + 1) = q * q + 2 * q * M + M * M + q + M := by
          calc
            (q + M) * (q + M + 1) = (q + M) * (q + M) + (q + M) := by
              ring
            _ = (q * q + 2 * q * M + M * M) + (q + M) := by
              ring
            _ = q * q + 2 * q * M + M * M + q + M := by
              ring
        rw [h₈] at *
        <;> nlinarith
      omega
    omega
  
  have h₂ : (2 * (q + M) + 1) ^ 2 ≥ 4 * r + 1 := by
    have h₃ : (q + M) * (q + M + 1) ≥ r := h₁
    have h₄ : (2 * (q + M) + 1) ^ 2 = 4 * ((q + M) * (q + M + 1)) + 1 := by
      calc
        (2 * (q + M) + 1) ^ 2 = (2 * (q + M) + 1) * (2 * (q + M) + 1) := by ring
        _ = 4 * (q + M) * (q + M) + 4 * (q + M) + 1 := by
          ring
        _ = 4 * ((q + M) * (q + M + 1)) + 1 := by
          ring
    rw [h₄]
    have h₅ : 4 * ((q + M) * (q + M + 1)) + 1 ≥ 4 * r + 1 := by
      have h₆ : (q + M) * (q + M + 1) ≥ r := h₁
      have h₇ : 4 * ((q + M) * (q + M + 1)) ≥ 4 * r := by
        exact Nat.mul_le_mul_left 4 h₆
      omega
    omega
  
  exact ⟨h₁, h₂⟩
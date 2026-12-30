import Mathlib

/-- Prove the saturation barrier for parallel distinguished-point collision search (van Oorschot-Wiener).
When (m * D)² ≥ r, the trail-termination overhead alone forces r ≤ (m * (T + D))² and D ≤ T + D. -/

theorem ECDLP_R1103_H3 (r m T D : ℕ) (h_saturation : (m * D) ^ 2 ≥ r) :
    r ≤ (m * (T + D)) ^ 2 ∧ D ≤ T + D := by
  have h₁ : r ≤ (m * (T + D)) ^ 2 := by
    have h₂ : (m * (T + D)) ^ 2 ≥ (m * D) ^ 2 := by
      have h₃ : m * (T + D) ≥ m * D := by
        have h₄ : T + D ≥ D := by
          omega
        have h₅ : m * (T + D) ≥ m * D := by
          exact Nat.mul_le_mul_left m h₄
        exact h₅
      have h₆ : (m * (T + D)) ^ 2 ≥ (m * D) ^ 2 := by
        -- Prove that if a ≥ b then a² ≥ b² for natural numbers
        have h₇ : m * D ≤ m * (T + D) := by omega
        have h₈ : (m * D) * (m * D) ≤ (m * (T + D)) * (m * (T + D)) := by
          exact Nat.mul_le_mul h₇ h₇
        simpa [pow_two] using h₈
      exact h₆
    have h₃ : (m * D) ^ 2 ≥ r := h_saturation
    omega
  
  have h₂ : D ≤ T + D := by
    have h₃ : D ≤ T + D := by
      omega
    exact h₃
  
  exact ⟨h₁, h₂⟩
import Mathlib

theorem ECDLP_R1103_H2 (r m T D C : ℕ) (h_collision : r ≤ (m * T) ^ 2) (h_emission : m * T ≤ C * D) :
    (r + (m * D) ^ 2 ≤ (m * (T + D)) ^ 2) ∧ (4 * m * T ≤ (C + D) ^ 2) := by
  have h₁ : r + (m * D) ^ 2 ≤ (m * (T + D)) ^ 2 := by
    have h₁₁ : (m * (T + D)) ^ 2 = (m * T + m * D) ^ 2 := by
      ring_nf
    rw [h₁₁]
    have h₁₂ : (m * T + m * D) ^ 2 = (m * T) ^ 2 + 2 * (m * T) * (m * D) + (m * D) ^ 2 := by
      ring_nf
    rw [h₁₂]
    have h₁₃ : r ≤ (m * T) ^ 2 := h_collision
    have h₁₄ : r + (m * D) ^ 2 ≤ (m * T) ^ 2 + (m * D) ^ 2 := by
      exact Nat.add_le_add_right h₁₃ _
    have h₁₅ : (m * T) ^ 2 + (m * D) ^ 2 ≤ (m * T) ^ 2 + 2 * (m * T) * (m * D) + (m * D) ^ 2 := by
      have h₁₆ : 0 ≤ 2 * (m * T) * (m * D) := by positivity
      have h₁₇ : (m * T) ^ 2 + (m * D) ^ 2 ≤ (m * T) ^ 2 + (m * D) ^ 2 + 2 * (m * T) * (m * D) := by
        exact Nat.le_add_right _ _
      have h₁₈ : (m * T) ^ 2 + (m * D) ^ 2 + 2 * (m * T) * (m * D) = (m * T) ^ 2 + 2 * (m * T) * (m * D) + (m * D) ^ 2 := by
        ring_nf
      rw [h₁₈] at h₁₇
      exact h₁₇
    omega
  
  have h₂ : 4 * m * T ≤ (C + D) ^ 2 := by
    have h₂₁ : (C + D) ^ 2 = C ^ 2 + 2 * C * D + D ^ 2 := by
      ring_nf
    rw [h₂₁]
    have h₂₂ : 4 * (C * D) ≤ C ^ 2 + 2 * C * D + D ^ 2 := by
      have h₂₃ : C ^ 2 + D ^ 2 ≥ 2 * C * D := by
        by_cases h : C ≤ D
        · have h₂₄ : C ≤ D := h
          have h₂₅ : C ^ 2 + D ^ 2 ≥ 2 * C * D := by
            nlinarith [mul_le_mul_of_nonneg_left h₂₄ (by positivity : 0 ≤ C), mul_le_mul_of_nonneg_left h₂₄ (by positivity : 0 ≤ D)]
          exact h₂₅
        · have h₂₄ : ¬C ≤ D := h
          have h₂₅ : D < C := by
            omega
          have h₂₆ : C ^ 2 + D ^ 2 ≥ 2 * C * D := by
            nlinarith [mul_le_mul_of_nonneg_left (by omega : D ≤ C) (by positivity : 0 ≤ D), mul_le_mul_of_nonneg_left (by omega : D ≤ C) (by positivity : 0 ≤ C)]
          exact h₂₆
      have h₂₄ : 4 * (C * D) ≤ C ^ 2 + 2 * C * D + D ^ 2 := by
        nlinarith
      exact h₂₄
    have h₂₃ : m * T ≤ C * D := h_emission
    have h₂₄ : 4 * m * T ≤ 4 * (C * D) := by
      have h₂₅ : 4 * m * T = 4 * (m * T) := by ring
      rw [h₂₅]
      have h₂₆ : 4 * (m * T) ≤ 4 * (C * D) := by
        exact Nat.mul_le_mul_left 4 h₂₃
      exact h₂₆
    have h₂₅ : 4 * m * T ≤ C ^ 2 + 2 * C * D + D ^ 2 := by
      calc
        4 * m * T ≤ 4 * (C * D) := h₂₄
        _ ≤ C ^ 2 + 2 * C * D + D ^ 2 := h₂₂
    omega
  
  exact ⟨h₁, h₂⟩
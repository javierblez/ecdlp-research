import Mathlib

theorem ECDLP_R1104_H1_largest_prime_factor (q m w_q W_PH : ℕ)
    (hq : q ≥ 2) (hm : m ≥ 1)
    (hwq : w_q * w_q ≥ q)
    (hW : W_PH ≥ w_q) :
    W_PH * W_PH ≥ q := by
  have h₁ : w_q ≤ W_PH := by exact hW
  have h₂ : w_q * w_q ≤ w_q * W_PH := by
    exact Nat.mul_le_mul_left w_q h₁
  have h₃ : w_q * W_PH = W_PH * w_q := by
    rw [mul_comm]
  have h₄ : W_PH * w_q ≤ W_PH * W_PH := by
    have h₄₁ : w_q ≤ W_PH := h₁
    -- Use the fact that if a ≤ b then c * a ≤ c * b
    have h₄₂ : W_PH * w_q ≤ W_PH * W_PH := by
      exact Nat.mul_le_mul_left W_PH h₄₁
    exact h₄₂
  have h₅ : w_q * w_q ≤ W_PH * W_PH := by
    have h₅₁ : w_q * w_q ≤ w_q * W_PH := h₂
    have h₅₂ : w_q * W_PH = W_PH * w_q := h₃
    have h₅₃ : W_PH * w_q ≤ W_PH * W_PH := h₄
    have h₅₄ : w_q * w_q ≤ W_PH * w_q := by
      rw [h₅₂] at h₅₁
      exact h₅₁
    have h₅₅ : w_q * w_q ≤ W_PH * W_PH := by
      exact le_trans h₅₄ h₅₃
    exact h₅₅
  have h₆ : W_PH * W_PH ≥ q := by
    have h₇ : w_q * w_q ≥ q := hwq
    have h₈ : W_PH * W_PH ≥ w_q * w_q := by
      exact le_of_not_gt fun h => by
        have h₉ : W_PH * W_PH < w_q * w_q := h
        have h₁₀ : w_q * w_q ≤ W_PH * W_PH := h₅
        omega
    omega
  exact h₆

theorem ECDLP_R1104_H1_prime_power (q e w_q W_pp : ℕ)
    (hq : q ≥ 2) (he : e ≥ 1)
    (hwq : w_q * w_q ≥ q)
    (hW : W_pp ≥ e * w_q) :
    W_pp * W_pp ≥ e * e * q := by
  have h₁ : e * w_q ≤ W_pp := by exact hW
  have h₂ : (e * w_q) * (e * w_q) ≤ (e * w_q) * W_pp := by
    exact Nat.mul_le_mul_left (e * w_q) h₁
  have h₃ : (e * w_q) * W_pp = W_pp * (e * w_q) := by
    rw [mul_comm]
  have h₄ : W_pp * (e * w_q) ≤ W_pp * W_pp := by
    have h₄₁ : e * w_q ≤ W_pp := h₁
    have h₄₂ : W_pp * (e * w_q) ≤ W_pp * W_pp := by
      exact Nat.mul_le_mul_left W_pp h₄₁
    exact h₄₂
  have h₅ : (e * w_q) * (e * w_q) ≤ W_pp * W_pp := by
    have h₅₁ : (e * w_q) * (e * w_q) ≤ (e * w_q) * W_pp := h₂
    have h₅₂ : (e * w_q) * W_pp = W_pp * (e * w_q) := h₃
    have h₅₃ : W_pp * (e * w_q) ≤ W_pp * W_pp := h₄
    have h₅₄ : (e * w_q) * (e * w_q) ≤ W_pp * (e * w_q) := by
      rw [h₅₂] at h₅₁
      exact h₅₁
    have h₅₅ : (e * w_q) * (e * w_q) ≤ W_pp * W_pp := by
      exact le_trans h₅₄ h₅₃
    exact h₅₅
  have h₆ : W_pp * W_pp ≥ (e * w_q) * (e * w_q) := by
    exact le_of_not_gt fun h => by
      have h₇ : W_pp * W_pp < (e * w_q) * (e * w_q) := h
      have h₈ : (e * w_q) * (e * w_q) ≤ W_pp * W_pp := h₅
      omega
  have h₇ : (e * w_q) * (e * w_q) = e * e * (w_q * w_q) := by
    ring
  have h₈ : W_pp * W_pp ≥ e * e * (w_q * w_q) := by
    have h₈₁ : W_pp * W_pp ≥ (e * w_q) * (e * w_q) := h₆
    have h₈₂ : (e * w_q) * (e * w_q) = e * e * (w_q * w_q) := h₇
    have h₈₃ : W_pp * W_pp ≥ e * e * (w_q * w_q) := by
      calc
        W_pp * W_pp ≥ (e * w_q) * (e * w_q) := h₈₁
        _ = e * e * (w_q * w_q) := by rw [h₈₂]
    exact h₈₃
  have h₉ : e * e * (w_q * w_q) ≥ e * e * q := by
    have h₁₀ : w_q * w_q ≥ q := hwq
    exact Nat.mul_le_mul_left (e * e) h₁₀
  have h₁₀ : W_pp * W_pp ≥ e * e * q := by
    have h₁₀₁ : W_pp * W_pp ≥ e * e * (w_q * w_q) := h₈
    have h₁₀₂ : e * e * (w_q * w_q) ≥ e * e * q := h₉
    have h₁₀₃ : W_pp * W_pp ≥ e * e * q := by
      calc
        W_pp * W_pp ≥ e * e * (w_q * w_q) := h₁₀₁
        _ ≥ e * e * q := h₁₀₂
    exact h₁₀₃
  exact h₁₀
import Mathlib
import Mathlib.Tactic

/-- Integer AM-GM inequality: for any natural numbers a b, we have (a + b)^2 ≥ 4ab. -/
lemma ECDLP_R1121_amgm_sq (a b : ℕ) : (a + b) ^ 2 ≥ 4 * a * b := by
  have h₁ : (a + b) ^ 2 = a ^ 2 + 2 * a * b + b ^ 2 := by
    ring
  have h₂ : a ^ 2 + b ^ 2 ≥ 2 * a * b := by
    have h₃ : a ≤ b ∨ b ≤ a := by
      by_cases h : a ≤ b
      · exact Or.inl h
      · exact Or.inr (by omega)
    cases h₃ with
    | inl h₃ =>
      have h₄ : b = a + (b - a) := by
        have h₅ : a ≤ b := h₃
        have h₆ : a + (b - a) = b := by
          have h₇ : a ≤ b := h₃
          omega
        omega
      have h₅ : a ^ 2 + b ^ 2 ≥ 2 * a * b := by
        rw [h₄]
        ring_nf at *
        <;>
        (try omega) <;>
        (try nlinarith)
      exact h₅
    | inr h₃ =>
      have h₄ : a = b + (a - b) := by
        have h₅ : b ≤ a := h₃
        have h₆ : b + (a - b) = a := by
          have h₇ : b ≤ a := h₃
          omega
        omega
      have h₅ : a ^ 2 + b ^ 2 ≥ 2 * a * b := by
        rw [h₄]
        ring_nf at *
        <;>
        (try omega) <;>
        (try nlinarith)
      exact h₅
  
  have h₃ : a ^ 2 + 2 * a * b + b ^ 2 ≥ 4 * a * b := by
    have h₄ : a ^ 2 + b ^ 2 ≥ 2 * a * b := h₂
    have h₅ : a ^ 2 + 2 * a * b + b ^ 2 = (a ^ 2 + b ^ 2) + 2 * a * b := by ring
    have h₆ : (a ^ 2 + b ^ 2) + 2 * a * b ≥ 2 * a * b + 2 * a * b := by
      have h₇ : a ^ 2 + b ^ 2 ≥ 2 * a * b := h₄
      omega
    have h₇ : 2 * a * b + 2 * a * b = 4 * a * b := by ring
    have h₈ : a ^ 2 + 2 * a * b + b ^ 2 ≥ 4 * a * b := by
      have h₉ : a ^ 2 + 2 * a * b + b ^ 2 = (a ^ 2 + b ^ 2) + 2 * a * b := by rw [h₅]
      have h₁₀ : (a ^ 2 + b ^ 2) + 2 * a * b ≥ 2 * a * b + 2 * a * b := h₆
      have h₁₁ : 2 * a * b + 2 * a * b = 4 * a * b := by rw [h₇]
      have h₁₂ : a ^ 2 + 2 * a * b + b ^ 2 ≥ 4 * a * b := by
        calc
          a ^ 2 + 2 * a * b + b ^ 2 = (a ^ 2 + b ^ 2) + 2 * a * b := by rw [h₅]
          _ ≥ 2 * a * b + 2 * a * b := h₆
          _ = 4 * a * b := by rw [h₇]
      exact h₁₂
    exact h₈
  
  have h₄ : (a + b) ^ 2 ≥ 4 * a * b := by
    have h₅ : (a + b) ^ 2 = a ^ 2 + 2 * a * b + b ^ 2 := by rw [h₁]
    have h₆ : a ^ 2 + 2 * a * b + b ^ 2 ≥ 4 * a * b := h₃
    have h₇ : (a + b) ^ 2 ≥ 4 * a * b := by
      calc
        (a + b) ^ 2 = a ^ 2 + 2 * a * b + b ^ 2 := by rw [h₁]
        _ ≥ 4 * a * b := h₃
    exact h₇
  exact h₄

/-- Main theorem ECDLP.R1121.H1:
    Given N ≤ m*T, m ≤ V, T+V ≤ W, prove 4*N ≤ W^2. -/
theorem ECDLP_R1121_H1 (N m T V W : ℕ) (h₁ : N ≤ m * T) (h₂ : m ≤ V) (h₃ : T + V ≤ W) : 4 * N ≤ W ^ 2 := by
  have h₄ : m * T ≤ T * V := by
    have h₄₁ : m ≤ V := h₂
    have h₄₂ : m * T ≤ V * T := by
      exact Nat.mul_le_mul_right T h₄₁
    have h₄₃ : V * T = T * V := by ring
    rw [h₄₃] at h₄₂
    exact h₄₂
  
  have h₅ : N ≤ T * V := by
    have h₅₁ : N ≤ m * T := h₁
    have h₅₂ : m * T ≤ T * V := h₄
    have h₅₃ : N ≤ T * V := by
      calc
        N ≤ m * T := h₅₁
        _ ≤ T * V := h₅₂
    exact h₅₃
  
  have h₆ : 4 * (T * V) ≤ (T + V) ^ 2 := by
    have h₆₁ : (T + V) ^ 2 ≥ 4 * T * V := ECDLP_R1121_amgm_sq T V
    have h₆₂ : 4 * T * V = 4 * (T * V) := by ring
    have h₆₃ : 4 * (T * V) ≤ (T + V) ^ 2 := by
      calc
        4 * (T * V) = 4 * T * V := by rw [h₆₂]
        _ ≤ (T + V) ^ 2 := h₆₁
    exact h₆₃
  
  have h₇ : 4 * N ≤ (T + V) ^ 2 := by
    have h₇₁ : 4 * N ≤ 4 * (T * V) := by
      have h₇₂ : N ≤ T * V := h₅
      have h₇₃ : 4 * N ≤ 4 * (T * V) := by
        exact Nat.mul_le_mul_left 4 h₇₂
      exact h₇₃
    have h₇₄ : 4 * (T * V) ≤ (T + V) ^ 2 := h₆
    have h₇₅ : 4 * N ≤ (T + V) ^ 2 := by
      calc
        4 * N ≤ 4 * (T * V) := h₇₁
        _ ≤ (T + V) ^ 2 := h₇₄
    exact h₇₅
  
  have h₈ : (T + V) ^ 2 ≤ W ^ 2 := by
    have h₈₁ : T + V ≤ W := h₃
    have h₈₂ : (T + V) ^ 2 ≤ W ^ 2 := by
      calc
        (T + V) ^ 2 = (T + V) * (T + V) := by ring
        _ ≤ W * (T + V) := by
          exact Nat.mul_le_mul_right (T + V) h₈₁
        _ ≤ W * W := by
          exact Nat.mul_le_mul_left W h₈₁
        _ = W ^ 2 := by ring
    exact h₈₂
  
  have h₉ : 4 * N ≤ W ^ 2 := by
    calc
      4 * N ≤ (T + V) ^ 2 := h₇
      _ ≤ W ^ 2 := h₈
  
  exact h₉

def ECDLP_R1121_H1_kangaroo (N m T V W_kang : ℕ) (h₁ : N ≤ m * T) (h₂ : m ≤ V) (h₃ : T + V ≤ W_kang) : 4 * N ≤ W_kang ^ 2 :=
  ECDLP_R1121_H1 N m T V W_kang h₁ h₂ h₃

def ECDLP_R1121_H1_parallel (N m T V W_par : ℕ) (h₁ : N ≤ m * T) (h₂ : m ≤ V) (h₃ : T + V ≤ W_par) : 4 * N ≤ W_par ^ 2 :=
  ECDLP_R1121_H1 N m T V W_par h₁ h₂ h₃

theorem ECDLP_R1121_main (N m T V W_kang W_par : ℕ)
    (h₁ : N ≤ m * T) (h₂ : m ≤ V) (h₃ : T + V ≤ W_kang) (h₄ : T + V ≤ W_par) :
    4 * N ≤ W_kang ^ 2 ∧ 4 * N ≤ W_par ^ 2 := by
  constructor
  · exact ECDLP_R1121_H1_kangaroo N m T V W_kang h₁ h₂ h₃
  · exact ECDLP_R1121_H1_parallel N m T V W_par h₁ h₂ h₄

def ECDLP_R1121_H1_root := ECDLP_R1121_main
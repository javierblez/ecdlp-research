import Mathlib

open Nat

namespace ECDLP.R1113

theorem H3_core (c ell U W r : ℕ)
  (hle : ell ≤ c)
  (hU : 2 ^ ell * U ≥ r)
  (hW : W ^ 2 ≥ U) :
  2 ^ c * W ^ 2 ≥ r := by
  have h₁ : 2 ^ ell * W ^ 2 ≥ 2 ^ ell * U := by
    exact Nat.mul_le_mul_left (2 ^ ell) hW
  have h₂ : 2 ^ ell * W ^ 2 ≥ r := by linarith [h₁, hU]
  have h₃ : 2 ^ ell ≤ 2 ^ c := by
    have h₃₁ : ell ≤ c := hle
    have h₃₂ : ell + (c - ell) = c := by omega
    have h₃₃ : 2 ^ c = 2 ^ ell * 2 ^ (c - ell) := by
      have h₃₃₁ : 2 ^ c = 2 ^ (ell + (c - ell)) := by rw [h₃₂]
      rw [h₃₃₁]
      rw [Nat.pow_add]
    have h₃₄ : 1 ≤ 2 ^ (c - ell) := by
      apply Nat.one_le_pow <;> norm_num <;> (try exact_mod_cast h₃₁)
    have h₃₅ : 2 ^ ell * 1 ≤ 2 ^ ell * 2 ^ (c - ell) := by
      exact Nat.mul_le_mul_left (2 ^ ell) h₃₄
    have h₃₆ : 2 ^ ell = 2 ^ ell * 1 := by ring_nf <;> rfl
    have h₃₇ : 2 ^ ell * 2 ^ (c - ell) = 2 ^ c := by
      rw [h₃₃]
      <;> linarith
    linarith [h₃₅, h₃₆, h₃₇]
  have h₄ : 2 ^ c * W ^ 2 ≥ 2 ^ ell * W ^ 2 := by
    have h₄₁ : 2 ^ ell ≤ 2 ^ c := h₃
    have h₄₂ : W ^ 2 * 2 ^ ell ≤ W ^ 2 * 2 ^ c := by
      exact Nat.mul_le_mul_left (W ^ 2) h₄₁
    have h₄₃ : W ^ 2 * 2 ^ c = 2 ^ c * W ^ 2 := by ring_nf <;> rfl
    have h₄₄ : W ^ 2 * 2 ^ ell = 2 ^ ell * W ^ 2 := by ring_nf <;> rfl
    linarith [h₄₂, h₄₃, h₄₄]
  linarith [h₂, h₄]

theorem H3_zero (U W r : ℕ)
  (hU : U ≥ r)
  (hW : W ^ 2 ≥ U) :
  W ^ 2 ≥ r := by linarith

theorem H3_hybrid (G T W_hyb r : ℕ)
  (hGT : G * T ≥ r)
  (hW : W_hyb ≥ G + T) :
  W_hyb ^ 2 ≥ 4 * r := by
  have h₁ : W_hyb ^ 2 ≥ (G + T) ^ 2 := by
    have h₁₁ : G + T ≤ W_hyb := by linarith
    have h₁₂ : (G + T) * (G + T) ≤ W_hyb * W_hyb := by
      have h₁₂₁ : (G + T) * (G + T) ≤ (G + T) * W_hyb := by exact Nat.mul_le_mul_left (G + T) h₁₁
      have h₁₂₂ : (G + T) * W_hyb ≤ W_hyb * W_hyb := by
        have h₁₂₂₁ : W_hyb * (G + T) ≤ W_hyb * W_hyb := by exact Nat.mul_le_mul_left W_hyb h₁₁
        have h₁₂₂₂ : W_hyb * (G + T) = (G + T) * W_hyb := by ring
        linarith
      linarith [h₁₂₁, h₁₂₂]
    have h₁₃ : (G + T) ^ 2 = (G + T) * (G + T) := by ring_nf <;> rfl
    have h₁₄ : W_hyb ^ 2 = W_hyb * W_hyb := by ring_nf <;> rfl
    linarith [h₁₂, h₁₃, h₁₄]
  have h₂ : (G + T) ^ 2 ≥ 4 * G * T := by
    have h₂₁ : G * G + T * T ≥ 2 * G * T := by
      by_cases hG : G ≤ T <;>
        (try omega) <;>
        (try
          {
            if hG : G ≤ T then
              have h₂₂ : T = G + (T - G : ℕ) := by omega
              rw [h₂₂]
              have h₂₃ : G * G + (G + (T - G : ℕ)) * (G + (T - G : ℕ)) ≥ 2 * G * (G + (T - G : ℕ)) := by
                have h₂₄ : (G + (T - G : ℕ)) * (G + (T - G : ℕ)) = G * G + 2 * G * (T - G : ℕ) + (T - G : ℕ) * (T - G : ℕ) := by ring_nf <;> rfl
                have h₂₅ : 2 * G * (G + (T - G : ℕ)) = 2 * G * G + 2 * G * (T - G : ℕ) := by ring_nf <;> rfl
                rw [h₂₄, h₂₅]
                have h₂₆ : 0 ≤ (T - G : ℕ) * (T - G : ℕ) := by positivity
                nlinarith [h₂₆]
              exact h₂₃
            else
              have h₂₂ : G = T + (G - T : ℕ) := by omega
              rw [h₂₂]
              have h₂₃ : (T + (G - T : ℕ)) * (T + (G - T : ℕ)) + T * T ≥ 2 * (T + (G - T : ℕ)) * T := by
                have h₂₄ : (T + (G - T : ℕ)) * (T + (G - T : ℕ)) = T * T + 2 * T * (G - T : ℕ) + (G - T : ℕ) * (G - T : ℕ) := by ring_nf <;> rfl
                have h₂₅ : 2 * (T + (G - T : ℕ)) * T = 2 * T * T + 2 * T * (G - T : ℕ) := by ring_nf <;> rfl
                rw [h₂₄, h₂₅]
                have h₂₆ : 0 ≤ (G - T : ℕ) * (G - T : ℕ) := by positivity
                nlinarith [h₂₆]
              exact h₂₃
          })
    have h₂₂ : (G + T) ^ 2 = G * G + 2 * G * T + T * T := by ring_nf <;> rfl
    have h₂₃ : 4 * G * T = 2 * G * T + 2 * G * T := by ring_nf <;> rfl
    nlinarith [h₂₁, h₂₂, h₂₃]
  have h₃ : 4 * G * T ≥ 4 * r := by nlinarith [hGT]
  linarith [h₁, h₂, h₃]

theorem main (c ell U W r G T W_hyb : ℕ)
  (hle : ell ≤ c)
  (hU : 2 ^ ell * U ≥ r)
  (hW : W ^ 2 ≥ U)
  (hGT : G * T ≥ r)
  (hWyb : W_hyb ≥ G + T) :
  2 ^ c * W ^ 2 ≥ r ∧ W_hyb ^ 2 ≥ 4 * r := by
  refine' ⟨_, _⟩
  · exact H3_core c ell U W r hle hU hW
  · exact H3_hybrid G T W_hyb r hGT hWyb

theorem ECDLP_R1113_H3 :
  ∀ (c ell U W r G T W_hyb : ℕ),
  (hle : ell ≤ c) → (hU : 2 ^ ell * U ≥ r) → (hW : W ^ 2 ≥ U) →
  (hGT : G * T ≥ r) → (hWyb : W_hyb ≥ G + T) →
  2 ^ c * W ^ 2 ≥ r ∧ W_hyb ^ 2 ≥ 4 * r := by
  intro c ell U W r G T W_hyb hle hU hW hGT hWyb
  exact main c ell U W r G T W_hyb hle hU hW hGT hWyb

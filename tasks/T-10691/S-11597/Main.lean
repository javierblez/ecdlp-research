-- Lean 4 formalization: ECDLP.R1115.H3 and ECDLP.R1115.main
-- Non-homomorphic x-coordinate truncation fallback conservation for Wagner k-sum on prime-order
-- elliptic curves (reduction wave R1115, Step 3, on T-0001 / D-05).
--
-- Theorem (H3). For all k, L, L₁, L₂, W_pre, W_res, W_tot, r : ℕ:
--   W_pre ≥ k * L        (k-sum precomputation work; no homomorphic quotient available)
--   W_res ≥ L₁ + L₂      (exact-target 2-way collision residual work)
--   L₁ * L₂ ≥ r          (collision floor for list sizes L₁, L₂)
--   W_tot ≥ W_pre + W_res (total work accounts precomputation plus fallback)
-- then:
--   W_tot ^ 2 ≥ (k * L) ^ 2 + 4 * r   (non-homomorphic fallback conservation)
--   W_tot ^ 2 ≥ r                      (the Ω(√r) floor survives the fallback)
--
-- Proof sketch:
--   W_tot ≥ W_pre + W_res ≥ k * L + (L₁ + L₂).
--   (L₁ + L₂) ^ 2 ≥ 4 * L₁ * L₂ ≥ 4 * r   (integer AM-GM)
--   (k * L + L₁ + L₂) ^ 2 ≥ (k * L) ^ 2 + (L₁ + L₂) ^ 2 ≥ (k * L) ^ 2 + 4 * r
--   squaring is monotone on ℕ, so W_tot ^ 2 ≥ (k * L + L₁ + L₂) ^ 2.
--   Hence W_tot ^ 2 ≥ (k * L) ^ 2 + 4 * r ≥ r. -/

import Mathlib

theorem ECDLP_R1115_H3 (k L L1 L2 W_pre W_res W_tot r : ℕ)
  (h_pre : W_pre ≥ k * L)
  (h_res : W_res ≥ L1 + L2)
  (h_coll : L1 * L2 ≥ r)
  (h_tot : W_tot ≥ W_pre + W_res) :
    W_tot ^ 2 ≥ (k * L) ^ 2 + 4 * r ∧ W_tot ^ 2 ≥ r := by
  have h₁ : W_tot ≥ k * L + (L1 + L2) := by
    omega

  have h₂ : (L1 + L2) ^ 2 ≥ 4 * (L1 * L2) := by
    -- Integer AM-GM: (L1 + L2)² - 4·L₁·L2 = (L1 - L2)² ≥ 0
    have h₂₁ : (0 : ℤ) ≤ ((↑L1 : ℤ) - (↑L2 : ℤ)) ^ 2 := sq_nonneg _
    have h₂₂ : (4 : ℤ) * ((↑L1 : ℤ) * (↑L2 : ℤ)) ≤ ((↑L1 : ℤ) + (↑L2 : ℤ)) ^ 2 := by
      nlinarith [sq_nonneg ((↑L1 : ℤ) - (↑L2 : ℤ))]
    have h₂₃ : ((4 * (L1 * L2) : ℕ) : ℤ) ≤ (((L1 + L2 : ℕ) ^ 2 : ℕ) : ℤ) := by
      push_cast at h₂₂ ⊢
      <;>
      (try exact h₂₂)
      <;>
      (try linarith [h₂₂])
      <;>
      (try nlinarith [sq_nonneg ((↑L1 : ℤ) - (↑L2 : ℤ))])
    exact Nat.cast_le.mp h₂₃
  
  have h₃ : (L1 + L2) ^ 2 ≥ 4 * r := by
    have h₃₁ : ((↑L1 : ℤ) * (↑L2 : ℤ) : ℤ) ≥ (↑r : ℤ) := by exact_mod_cast h_coll
    have h₃₂ : ((↑L1 : ℤ) + (↑L2 : ℤ)) ^ 2 ≥ (4 : ℤ) * (↑r : ℤ) := by
      nlinarith [sq_nonneg ((↑L1 : ℤ) - (↑L2 : ℤ)), h₃₁]
    exact_mod_cast h₃₂
  
  have h₄ : (k * L + (L1 + L2)) ^ 2 ≥ (k * L) ^ 2 + 4 * r := by
    have h₄₁ : (k * L + (L1 + L2)) ^ 2 ≥ (k * L) ^ 2 + (L1 + L2) ^ 2 := by
      have h₄₁₁ : (k * L + (L1 + L2)) ^ 2 = (k * L) ^ 2 + 2 * (k * L) * (L1 + L2) + (L1 + L2) ^ 2 := by
        ring_nf
      rw [h₄₁₁]
      have h₄₁₂ : 0 ≤ (2 : ℕ) * (k * L) * (L1 + L2) := by positivity
      linarith [h₄₁₂]
  
    have h₄₂ : (k * L) ^ 2 + (L1 + L2) ^ 2 ≥ (k * L) ^ 2 + 4 * r := by
      have h₄₂₁ : (L1 + L2) ^ 2 ≥ 4 * r := h₃
      omega
  
    calc
      (k * L + (L1 + L2)) ^ 2 ≥ (k * L) ^ 2 + (L1 + L2) ^ 2 := h₄₁
      _ ≥ (k * L) ^ 2 + 4 * r := h₄₂
  
  -- Multiplication on the left by any c : ℕ is monotone (proved by induction),
  -- since this Mathlib has no Nat.mul_le_mul_of_le_* lemmas.
  have h₅ : ∀ c : ℕ, c * (k * L + (L1 + L2)) ≤ c * W_tot := by
    intro c
    induction c with
    | zero => norm_num
    | succ c ih =>
      have h₅₁ : c * (k * L + (L1 + L2)) ≤ c * W_tot := ih
      have h₅₂ : k * L + (L1 + L2) ≤ W_tot := by omega
      calc
        (c.succ) * (k * L + (L1 + L2)) = c * (k * L + (L1 + L2)) + (k * L + (L1 + L2)) := by
          rw [show (c.succ : ℕ) = c + 1 by rfl]
          rw [add_mul]
          rw [one_mul]
          <;> rfl
        _ ≤ c * W_tot + (k * L + (L1 + L2)) := by gcongr <;> omega
        _ ≤ c * W_tot + W_tot := by gcongr <;> omega
        _ = (c.succ) * W_tot := by
          rw [show (c.succ : ℕ) = c + 1 by rfl]
          rw [add_mul]
          rw [one_mul]
          <;> rfl
  
  have h₆ : (k * L + (L1 + L2)) ^ 2 ≤ W_tot ^ 2 := by
    have h₆₁ : (k * L + (L1 + L2)) * (k * L + (L1 + L2)) ≤ (k * L + (L1 + L2)) * W_tot := by
      have h₆₁₁ := h₅ (k * L + (L1 + L2))
      exact h₆₁₁
    have h₆₂ : (k * L + (L1 + L2)) * W_tot ≤ W_tot * W_tot := by
      have h₆₂₁ := h₅ W_tot
      have h₆₂₂ : (k * L + (L1 + L2)) * W_tot = W_tot * (k * L + (L1 + L2)) := by ring
      rw [h₆₂₂]
      exact h₆₂₁
    have h₆₃ : (k * L + (L1 + L2)) ^ 2 = (k * L + (L1 + L2)) * (k * L + (L1 + L2)) := by ring_nf
    have h₆₄ : W_tot ^ 2 = W_tot * W_tot := by ring_nf
    rw [h₆₃, h₆₄]
    calc
      (k * L + (L1 + L2)) * (k * L + (L1 + L2)) ≤ (k * L + (L1 + L2)) * W_tot := h₆₁
      _ ≤ W_tot * W_tot := h₆₂
  
  have h₇ : W_tot ^ 2 ≥ (k * L) ^ 2 + 4 * r := by
    calc
      W_tot ^ 2 ≥ (k * L + (L1 + L2)) ^ 2 := by
        linarith [h₆]
      _ ≥ (k * L) ^ 2 + 4 * r := h₄
  
  have h₈ : W_tot ^ 2 ≥ r := by
    have h₈₁ : W_tot ^ 2 ≥ (k * L) ^ 2 + 4 * r := h₇
    have h₈₂ : (k * L) ^ 2 + 4 * r ≥ r := by
      nlinarith
    linarith [h₈₁, h₈₂]
  
  exact ⟨h₇, h₈⟩

theorem ECDLP_R1115_main (k L L1 L2 W_pre W_res W_tot r : ℕ)
  (h_pre : W_pre ≥ k * L)
  (h_res : W_res ≥ L1 + L2)
  (h_coll : L1 * L2 ≥ r)
  (h_tot : W_tot ≥ W_pre + W_res) :
    W_tot ^ 2 ≥ (k * L) ^ 2 + 4 * r ∧ W_tot ^ 2 ≥ r := by
  exact ECDLP_R1115_H3 k L L1 L2 W_pre W_res W_tot r h_pre h_res h_coll h_tot

namespace ECDLP
namespace R1115
theorem H3 (k L L1 L2 W_pre W_res W_tot r : ℕ)
  (h_pre : W_pre ≥ k * L)
  (h_res : W_res ≥ L1 + L2)
  (h_coll : L1 * L2 ≥ r)
  (h_tot : W_tot ≥ W_pre + W_res) :
    W_tot ^ 2 ≥ (k * L) ^ 2 + 4 * r ∧ W_tot ^ 2 ≥ r :=
  _root_.ECDLP_R1115_H3 k L L1 L2 W_pre W_res W_tot r h_pre h_res h_coll h_tot

theorem main (k L L1 L2 W_pre W_res W_tot r : ℕ)
  (h_pre : W_pre ≥ k * L)
  (h_res : W_res ≥ L1 + L2)
  (h_coll : L1 * L2 ≥ r)
  (h_tot : W_tot ≥ W_pre + W_res) :
    W_tot ^ 2 ≥ (k * L) ^ 2 + 4 * r ∧ W_tot ^ 2 ≥ r :=
  _root_.ECDLP_R1115_main k L L1 L2 W_pre W_res W_tot r h_pre h_res h_coll h_tot
end R1115
end ECDLP

import Mathlib

open Nat

namespace ECDLP.R1116

theorem H3_core (m W_steps W_eval C_psi r : ℕ)
  (hm_pos : 1 ≤ m)
  (h_orbit : m * W_steps ^ 2 ≥ r - 1)
  (h_work : W_eval ≥ C_psi * W_steps) :
  m * W_eval ^ 2 ≥ C_psi ^ 2 * (r - 1) := by
  have h₁ : W_eval ^ 2 ≥ C_psi ^ 2 * W_steps ^ 2 := by
    have h₁₁ : C_psi * W_steps ≤ W_eval := by linarith [h_work]
    calc
      W_eval ^ 2 = W_eval * W_eval := by ring
      _ ≥ (C_psi * W_steps) * W_eval := by
        have h₁₂ : W_eval * (C_psi * W_steps) ≤ W_eval * W_eval := by
          exact Nat.mul_le_mul_left W_eval h₁₁
        have h₁₃ : W_eval * (C_psi * W_steps) = (C_psi * W_steps) * W_eval := by ring
        linarith
      _ ≥ (C_psi * W_steps) * (C_psi * W_steps) := by
        have h₁₄ : (C_psi * W_steps) * (C_psi * W_steps) ≤ (C_psi * W_steps) * W_eval := by
          exact Nat.mul_le_mul_left (C_psi * W_steps) h₁₁
        linarith
      _ = C_psi ^ 2 * W_steps ^ 2 := by
        ring_nf
        <;> simp [Nat.pow_two, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
        <;> ring_nf
  
  have h₂ : m * W_eval ^ 2 ≥ m * (C_psi ^ 2 * W_steps ^ 2) := by
    have h₂₁ : W_eval ^ 2 ≥ C_psi ^ 2 * W_steps ^ 2 := h₁
    exact Nat.mul_le_mul_left m h₂₁
  
  have h₃ : m * (C_psi ^ 2 * W_steps ^ 2) = C_psi ^ 2 * (m * W_steps ^ 2) := by
    ring_nf
    <;> simp [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
    <;> ring_nf
  
  have h₄ : m * W_eval ^ 2 ≥ C_psi ^ 2 * (m * W_steps ^ 2) := by
    linarith [h₂, h₃]
  
  have h₅ : C_psi ^ 2 * (m * W_steps ^ 2) ≥ C_psi ^ 2 * (r - 1) := by
    have h₅₁ : m * W_steps ^ 2 ≥ r - 1 := h_orbit
    exact Nat.mul_le_mul_left (C_psi ^ 2) h₅₁
  
  have h₆ : m * W_eval ^ 2 ≥ C_psi ^ 2 * (r - 1) := by
    linarith [h₄, h₅]
  
  exact h₆

theorem H3_collapse (m W_eval C_psi r : ℕ)
  (hm_pos : 1 ≤ m)
  (h_cancel : m * W_eval ^ 2 ≥ C_psi ^ 2 * (r - 1))
  (h_le : C_psi ^ 2 ≥ m) :
  W_eval ^ 2 ≥ r - 1 := by
  have h₁ : 0 < m := by linarith [hm_pos]
  have h₂ : C_psi ^ 2 * (r - 1) ≥ m * (r - 1) := by
    have h₃ : (r - 1) * C_psi ^ 2 ≥ (r - 1) * m := by
      exact Nat.mul_le_mul_left (r - 1) h_le
    have h₄ : (r - 1) * C_psi ^ 2 = C_psi ^ 2 * (r - 1) := by ring
    have h₅ : (r - 1) * m = m * (r - 1) := by ring
    linarith
  have h₃ : m * W_eval ^ 2 ≥ m * (r - 1) := by
    linarith [h_cancel, h₂]
  -- Prove W_eval² ≥ r-1 from m * W_eval² ≥ m * (r-1) and m > 0
  have h₄ : W_eval ^ 2 ≥ r - 1 := by
    by_contra h₄₁
    have h₄₂ : W_eval ^ 2 < r - 1 := by
      have h₄₃ : ¬W_eval ^ 2 ≥ r - 1 := h₄₁
      have h₄₄ : W_eval ^ 2 < r - 1 := by
        by_contra h₄₅
        have h₄₆ : r - 1 ≤ W_eval ^ 2 := by omega
        omega
      exact h₄₄
    -- m * W_eval² < m * (r-1) since m > 0
    have h₄₅ : m * W_eval ^ 2 < m * (r - 1) := by
      nlinarith [h₁, h₄₂]
    -- Contradiction with h₃
    linarith
  exact h₄

theorem main (m W_steps W_eval C_psi r : ℕ)
  (hm_pos : 1 ≤ m)
  (h_orbit : m * W_steps ^ 2 ≥ r - 1)
  (h_work : W_eval ≥ C_psi * W_steps) :
  m * W_eval ^ 2 ≥ C_psi ^ 2 * (r - 1) := by
  exact H3_core m W_steps W_eval C_psi r hm_pos h_orbit h_work

theorem ECDLP_R1116_H3 :
  ∀ (m W_steps W_eval C_psi r : ℕ),
  (hm_pos : 1 ≤ m) → (h_orbit : m * W_steps ^ 2 ≥ r - 1) →
  (h_work : W_eval ≥ C_psi * W_steps) →
  m * W_eval ^ 2 ≥ C_psi ^ 2 * (r - 1) := by
  intro m W_steps W_eval C_psi r hm_pos h_orbit h_work
  exact main m W_steps W_eval C_psi r hm_pos h_orbit h_work

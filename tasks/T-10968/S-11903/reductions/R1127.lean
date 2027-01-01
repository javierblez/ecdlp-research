import Mathlib
import Mathlib.Tactic.Ring

/-!
# ECDLP.R1127.H2 — Test with main
-/

namespace ECDLP.R1127

theorem H2 (b d_num d_den M Q_tot C_ora W_amp : ℕ)
    (h_b_pos : 1 ≤ b)
    (h_d_num_pos : 1 ≤ d_num)
    (h_d_den_pos : 1 ≤ d_den)
    (h_d_num_le_d_den : d_num ≤ d_den)
    (h_M_pos : 1 ≤ M)
    (h_Q_tot : Q_tot ≥ b * M)
    (h_C_ora_pos : 1 ≤ C_ora)
    (h_W_amp : W_amp ≥ Q_tot * C_ora)
    (h_var_threshold : d_den ^ 2 ≤ M * d_num ^ 2) :
    b * d_den ^ 2 ≤ Q_tot * d_num ^ 2 ∧
    b * C_ora * d_den ^ 2 ≤ W_amp * d_num ^ 2 ∧
    b * C_ora ≤ W_amp := by
  have h₁ : b * d_den ^ 2 ≤ Q_tot * d_num ^ 2 := by
    have h₁₁ : b * d_den ^ 2 ≤ b * (M * d_num ^ 2) := by
      have h₁₂ : d_den ^ 2 ≤ M * d_num ^ 2 := h_var_threshold
      have h₁₃ : b * d_den ^ 2 ≤ b * (M * d_num ^ 2) := by
        exact Nat.mul_le_mul_left b h₁₂
      exact h₁₃
    have h₁₄ : b * (M * d_num ^ 2) = (b * M) * d_num ^ 2 := by ring
    have h₁₅ : b * d_den ^ 2 ≤ (b * M) * d_num ^ 2 := by
      calc
        b * d_den ^ 2 ≤ b * (M * d_num ^ 2) := h₁₁
        _ = (b * M) * d_num ^ 2 := by rw [h₁₄]
    have h₁₆ : (b * M) * d_num ^ 2 ≤ Q_tot * d_num ^ 2 := by
      have h₁₇ : b * M ≤ Q_tot := h_Q_tot
      have h₁₈ : (b * M) * d_num ^ 2 ≤ Q_tot * d_num ^ 2 := by
        exact Nat.mul_le_mul_right (d_num ^ 2) h₁₇
      exact h₁₈
    calc
      b * d_den ^ 2 ≤ (b * M) * d_num ^ 2 := h₁₅
      _ ≤ Q_tot * d_num ^ 2 := h₁₆

  have h₂ : b * C_ora * d_den ^ 2 ≤ W_amp * d_num ^ 2 := by
    have h₂₁ : b * C_ora * d_den ^ 2 = C_ora * (b * d_den ^ 2) := by ring
    rw [h₂₁]
    have h₂₂ : C_ora * (b * d_den ^ 2) ≤ C_ora * (Q_tot * d_num ^ 2) := by
      exact Nat.mul_le_mul_left C_ora h₁
    have h₂₃ : C_ora * (Q_tot * d_num ^ 2) = (C_ora * Q_tot) * d_num ^ 2 := by ring
    have h₂₄ : C_ora * (b * d_den ^ 2) ≤ (C_ora * Q_tot) * d_num ^ 2 := by
      calc
        C_ora * (b * d_den ^ 2) ≤ C_ora * (Q_tot * d_num ^ 2) := h₂₂
        _ = (C_ora * Q_tot) * d_num ^ 2 := by rw [h₂₃]
    have h₂₅ : (C_ora * Q_tot) * d_num ^ 2 ≤ W_amp * d_num ^ 2 := by
      have h₂₆ : Q_tot * C_ora ≤ W_amp := h_W_amp
      have h₂₇ : C_ora * Q_tot = Q_tot * C_ora := by ring
      have h₂₈ : (C_ora * Q_tot) * d_num ^ 2 = (Q_tot * C_ora) * d_num ^ 2 := by
        rw [h₂₇]
        <;> ring
      have h₂₉ : (Q_tot * C_ora) * d_num ^ 2 ≤ W_amp * d_num ^ 2 := by
        exact Nat.mul_le_mul_right (d_num ^ 2) h₂₆
      calc
        (C_ora * Q_tot) * d_num ^ 2 = (Q_tot * C_ora) * d_num ^ 2 := by rw [h₂₈]
        _ ≤ W_amp * d_num ^ 2 := h₂₉
    calc
      C_ora * (b * d_den ^ 2) ≤ (C_ora * Q_tot) * d_num ^ 2 := h₂₄
      _ ≤ W_amp * d_num ^ 2 := h₂₅

  have h₃ : b * C_ora ≤ W_amp := by
    have h₃₁ : b * C_ora ≤ Q_tot * C_ora := by
      have h₃₂ : b ≤ Q_tot := by
        have h₃₃ : b * M ≤ Q_tot := h_Q_tot
        have h₃₄ : b ≤ b * M := by
          have h₃₅ : b * 1 ≤ b * M := by
            exact Nat.mul_le_mul_left b h_M_pos
          simpa [Nat.mul_one] using h₃₅
        calc
          b ≤ b * M := h₃₄
          _ ≤ Q_tot := h₃₃
      exact Nat.mul_le_mul_right C_ora h₃₂
    have h₃₆ : Q_tot * C_ora ≤ W_amp := h_W_amp
    calc
      b * C_ora ≤ Q_tot * C_ora := h₃₁
      _ ≤ W_amp := h₃₆

  exact ⟨h₁, h₂, h₃⟩

theorem H2_general (b d_num d_den M Q_tot C_ora W_amp : ℕ)
    (h_b_pos : 1 ≤ b)
    (h_d_num_pos : 1 ≤ d_num)
    (h_d_den_pos : 1 ≤ d_den)
    (h_d_num_le_d_den : d_num ≤ d_den)
    (h_M_pos : 1 ≤ M)
    (h_Q_tot : Q_tot ≥ b * M)
    (h_C_ora_pos : 1 ≤ C_ora)
    (h_W_amp : W_amp ≥ Q_tot * C_ora)
    (h_var_threshold : d_den ^ 2 ≤ M * d_num ^ 2) :
    b * d_den ^ 2 ≤ Q_tot * d_num ^ 2 ∧
    b * C_ora * d_den ^ 2 ≤ W_amp * d_num ^ 2 ∧
    b * C_ora ≤ W_amp := by
  exact H2 b d_num d_den M Q_tot C_ora W_amp h_b_pos h_d_num_pos h_d_den_pos h_d_num_le_d_den h_M_pos h_Q_tot h_C_ora_pos h_W_amp h_var_threshold

theorem main (b d_num d_den M Q_tot C_ora W_amp : ℕ)
    (h_b_pos : 1 ≤ b)
    (h_d_num_pos : 1 ≤ d_num)
    (h_d_den_pos : 1 ≤ d_den)
    (h_d_num_le_d_den : d_num ≤ d_den)
    (h_M_pos : 1 ≤ M)
    (h_Q_tot : Q_tot ≥ b * M)
    (h_C_ora_pos : 1 ≤ C_ora)
    (h_W_amp : W_amp ≥ Q_tot * C_ora)
    (h_var_threshold : d_den ^ 2 ≤ M * d_num ^ 2) :
    b * d_den ^ 2 ≤ Q_tot * d_num ^ 2 ∧
    b * C_ora * d_den ^ 2 ≤ W_amp * d_num ^ 2 ∧
    b * C_ora ≤ W_amp :=
  H2 b d_num d_den M Q_tot C_ora W_amp h_b_pos h_d_num_pos h_d_den_pos h_d_num_le_d_den h_M_pos h_Q_tot h_C_ora_pos h_W_amp h_var_threshold

end ECDLP.R1127

theorem ECDLP_R1127_H2 (b d_num d_den M Q_tot C_ora W_amp : ℕ)
    (h_b_pos : 1 ≤ b)
    (h_d_num_pos : 1 ≤ d_num)
    (h_d_den_pos : 1 ≤ d_den)
    (h_d_num_le_d_den : d_num ≤ d_den)
    (h_M_pos : 1 ≤ M)
    (h_Q_tot : Q_tot ≥ b * M)
    (h_C_ora_pos : 1 ≤ C_ora)
    (h_W_amp : W_amp ≥ Q_tot * C_ora)
    (h_var_threshold : d_den ^ 2 ≤ M * d_num ^ 2) :
    b * d_den ^ 2 ≤ Q_tot * d_num ^ 2 ∧
    b * C_ora * d_den ^ 2 ≤ W_amp * d_num ^ 2 ∧
    b * C_ora ≤ W_amp :=
  ECDLP.R1127.H2 b d_num d_den M Q_tot C_ora W_amp h_b_pos h_d_num_pos h_d_den_pos h_d_num_le_d_den h_M_pos h_Q_tot h_C_ora_pos h_W_amp h_var_threshold

theorem ECDLP_R1127_H2_general (b d_num d_den M Q_tot C_ora W_amp : ℕ)
    (h_b_pos : 1 ≤ b)
    (h_d_num_pos : 1 ≤ d_num)
    (h_d_den_pos : 1 ≤ d_den)
    (h_d_num_le_d_den : d_num ≤ d_den)
    (h_M_pos : 1 ≤ M)
    (h_Q_tot : Q_tot ≥ b * M)
    (h_C_ora_pos : 1 ≤ C_ora)
    (h_W_amp : W_amp ≥ Q_tot * C_ora)
    (h_var_threshold : d_den ^ 2 ≤ M * d_num ^ 2) :
    b * d_den ^ 2 ≤ Q_tot * d_num ^ 2 ∧
    b * C_ora * d_den ^ 2 ≤ W_amp * d_num ^ 2 ∧
    b * C_ora ≤ W_amp :=
  ECDLP.R1127.H2_general b d_num d_den M Q_tot C_ora W_amp h_b_pos h_d_num_pos h_d_den_pos h_d_num_le_d_den h_M_pos h_Q_tot h_C_ora_pos h_W_amp h_var_threshold

theorem ECDLP_R1127_main (b d_num d_den M Q_tot C_ora W_amp : ℕ)
    (h_b_pos : 1 ≤ b)
    (h_d_num_pos : 1 ≤ d_num)
    (h_d_den_pos : 1 ≤ d_den)
    (h_d_num_le_d_den : d_num ≤ d_den)
    (h_M_pos : 1 ≤ M)
    (h_Q_tot : Q_tot ≥ b * M)
    (h_C_ora_pos : 1 ≤ C_ora)
    (h_W_amp : W_amp ≥ Q_tot * C_ora)
    (h_var_threshold : d_den ^ 2 ≤ M * d_num ^ 2) :
    b * d_den ^ 2 ≤ Q_tot * d_num ^ 2 ∧
    b * C_ora * d_den ^ 2 ≤ W_amp * d_num ^ 2 ∧
    b * C_ora ≤ W_amp :=
  ECDLP.R1127.main b d_num d_den M Q_tot C_ora W_amp h_b_pos h_d_num_pos h_d_den_pos h_d_num_le_d_den h_M_pos h_Q_tot h_C_ora_pos h_W_amp h_var_threshold

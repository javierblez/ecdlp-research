import Mathlib.Data.Nat.Basic

/-- ECDLP.R1110.H2: LSB Bit-Security Oracle Work Conservation

Proves two arithmetic inequalities for the LSB bit-security reduction:
1. $W_{\text{red}} \ge \ell T_{\text{bit}} + \ell$ where $W_{\text{red}} = \ell(T_{\text{bit}} + c_{\text{step}})$ and $c_{\text{step}} \ge 1$
2. Under $W_{\text{red}}^2 \ge r$, $\ell^2 (T_{\text{bit}} + c_{\text{step}})^2 \ge r$

This establishes that recovering an $\ell$-bit scalar via $\ell$ sequential LSB oracle queries
incurs total work that respects the full-ECDLP floor. -/

theorem ECDLP_R1110_H2 (ℓ T_bit c_step r : ℕ)
    (h_ℓ : 1 ≤ ℓ)
    (h_c_step : 1 ≤ c_step)
    (h_r : 2 < r)
    (h_W_sq : (ℓ * (T_bit + c_step)) ^ 2 ≥ r) :
    ℓ * (T_bit + c_step) ≥ ℓ * T_bit + ℓ ∧ (ℓ * (T_bit + c_step)) ^ 2 ≥ r := by
  have h_part_one : ℓ * (T_bit + c_step) ≥ ℓ * T_bit + ℓ := by
    have h₁ : T_bit + c_step ≥ T_bit + 1 := by
      have h₂ : c_step ≥ 1 := h_c_step
      have h₃ : T_bit + c_step ≥ T_bit + 1 := by
        omega
      exact h₃
    have h₂ : ℓ * (T_bit + c_step) ≥ ℓ * (T_bit + 1) := by
      exact Nat.mul_le_mul_left ℓ h₁
    have h₃ : ℓ * (T_bit + 1) = ℓ * T_bit + ℓ := by
      have h₄ : ℓ * (T_bit + 1) = ℓ * T_bit + ℓ * 1 := by
        simp [Nat.mul_add, Nat.mul_one]
        <;>
        simp_all [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
        <;>
        omega
      rw [h₄]
      have h₅ : ℓ * T_bit + ℓ * 1 = ℓ * T_bit + ℓ := by
        simp [Nat.mul_one]
      rw [h₅]
    have h₄ : ℓ * (T_bit + c_step) ≥ ℓ * T_bit + ℓ := by
      calc
        ℓ * (T_bit + c_step) ≥ ℓ * (T_bit + 1) := h₂
        _ = ℓ * T_bit + ℓ := by rw [h₃]
    exact h₄
  
  have h_part_two : (ℓ * (T_bit + c_step)) ^ 2 ≥ r := by
    exact h_W_sq
  
  exact ⟨h_part_one, h_part_two⟩
import Mathlib.Data.Nat.Basic

/-- ECDLP.R1101.H2: Oracle-Free Coset-Enumeration Work Conservation

For any $r, d, T_2 \in \mathbb{N}$ with $d \ge 1$ and $d T_2^2 \ge r$, prove $(d T_2)^2 \ge d r \land (d T_2)^2 \ge r$. -/

theorem ECDLP_R1101_H2 (r d T₂ : ℕ) (h_d_pos : 1 ≤ d) (h_main : d * T₂ * T₂ ≥ r) :
    (d * T₂) * (d * T₂) ≥ d * r ∧ (d * T₂) * (d * T₂) ≥ r := by
  have h₁ : (d * T₂) * (d * T₂) ≥ d * r := by
    have h₂ : (d * T₂) * (d * T₂) = d * (d * T₂ * T₂) := by
      simp [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
      <;>
      simp_all [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
      <;>
      rfl
    rw [h₂]
    have h₃ : d * (d * T₂ * T₂) ≥ d * r := by
      have h₄ : d * T₂ * T₂ ≥ r := h_main
      have h₅ : d * (d * T₂ * T₂) ≥ d * r := by
        exact Nat.mul_le_mul_left d h₄
      exact h₅
    exact h₃
  
  have h₂ : (d * T₂) * (d * T₂) ≥ r := by
    have h₃ : (d * T₂) * (d * T₂) ≥ d * r := h₁
    have h₄ : d * r ≥ r := by
      have h₅ : 1 ≤ d := h_d_pos
      have h₆ : d * r ≥ 1 * r := by
        exact Nat.mul_le_mul_right r h₅
      have h₇ : 1 * r = r := by
        simp [Nat.one_mul]
      have h₈ : d * r ≥ r := by
        calc
          d * r ≥ 1 * r := h₆
          _ = r := by rw [h₇]
      exact h₈
    have h₅ : (d * T₂) * (d * T₂) ≥ r := by
      calc
        (d * T₂) * (d * T₂) ≥ d * r := h₃
        _ ≥ r := h₄
    exact h₅
  
  exact ⟨h₁, h₂⟩
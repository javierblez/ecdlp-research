import Mathlib

/-- Prove that for any r, d, T₂ ∈ ℕ with d ≥ 1 and d * T₂² ≥ r, we have (d * T₂)² ≥ d * r ∧ (d * T₂)² ≥ r. -/

theorem ECDLP_R1101_H2 (r d T2 : ℕ) (hd : 1 ≤ d) (h : d * T2 * T2 ≥ r) :
    (d * T2) * (d * T2) ≥ d * r ∧ (d * T2) * (d * T2) ≥ r := by
  have h₁ : (d * T2) * (d * T2) ≥ d * r := by
    have h₂ : (d * T2) * (d * T2) = d * (d * T2 * T2) := by
      ring_nf
      <;>
      simp [mul_assoc, mul_comm, mul_left_comm]
      <;>
      ring_nf at *
      <;>
      simp_all [mul_assoc, mul_comm, mul_left_comm]
      <;>
      nlinarith
    rw [h₂]
    have h₃ : d * T2 * T2 ≥ r := h
    have h₄ : d * (d * T2 * T2) ≥ d * r := by
      exact Nat.mul_le_mul_left d h₃
    exact h₄
  
  have h₂ : (d * T2) * (d * T2) ≥ r := by
    have h₃ : (d * T2) * (d * T2) = d * (d * T2 * T2) := by
      ring_nf
      <;>
      simp [mul_assoc, mul_comm, mul_left_comm]
      <;>
      ring_nf at *
      <;>
      simp_all [mul_assoc, mul_comm, mul_left_comm]
      <;>
      nlinarith
    rw [h₃]
    have h₄ : d * T2 * T2 ≥ r := h
    have h₅ : d * (d * T2 * T2) ≥ d * r := by
      exact Nat.mul_le_mul_left d h₄
    have h₆ : d * r ≥ r := by
      have h₇ : 1 ≤ d := hd
      have h₈ : d * r ≥ 1 * r := by
        exact Nat.mul_le_mul_right r h₇
      have h₉ : 1 * r = r := by simp [Nat.one_mul]
      have h₁₀ : d * r ≥ r := by
        calc
          d * r ≥ 1 * r := h₈
          _ = r := by rw [h₉]
      exact h₁₀
    have h₇ : d * (d * T2 * T2) ≥ r := by
      calc
        d * (d * T2 * T2) ≥ d * r := h₅
        _ ≥ r := h₆
    exact h₇
  
  exact ⟨h₁, h₂⟩
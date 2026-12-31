import Mathlib

namespace ECDLP.R1115

/-- H1: 2-Way List-Collision Work Conservation
For any list sizes L₁, L₂ ∈ ℕ covering the subgroup (L₁ · L₂ ≥ r) and total work W ≥ L₁ + L₂,
the quadratic work floor W² ≥ 4r holds unconditionally. -/
theorem H1 {L₁ L₂ W r : ℕ}
  (h_mul : L₁ * L₂ ≥ r)
  (h_sum : W ≥ L₁ + L₂) :
  W * W ≥ 4 * r := by
  have h_amgm : (L₁ + L₂) * (L₁ + L₂) ≥ 4 * (L₁ * L₂) := by
    have h₁ : (L₁ + L₂) * (L₁ + L₂) = L₁ * L₁ + 2 * (L₁ * L₂) + L₂ * L₂ := by
      ring
    rw [h₁]
    have h₂ : L₁ * L₁ + L₂ * L₂ ≥ 2 * (L₁ * L₂) := by
      cases' le_total L₁ L₂ with h h <;>
        nlinarith [mul_self_nonneg (L₁ - L₂), mul_self_nonneg (L₂ - L₁)]
    nlinarith
  
  have h_main : W * W ≥ 4 * r := by
    have h₃ : W * W ≥ (L₁ + L₂) * (L₁ + L₂) := by
      have h₄ : W ≥ L₁ + L₂ := h_sum
      nlinarith
    have h₄ : (L₁ + L₂) * (L₁ + L₂) ≥ 4 * (L₁ * L₂) := h_amgm
    have h₅ : 4 * (L₁ * L₂) ≥ 4 * r := by
      have h₆ : L₁ * L₂ ≥ r := h_mul
      have h₇ : 4 * (L₁ * L₂) ≥ 4 * r := by
        nlinarith
      exact h₇
    nlinarith
  
  exact h_main

end ECDLP.R1115
import Mathlib

/-- Saturation barrier for parallel distinguished-point collision search (ECDLP.R1103.H3).

Step 3 of reduction wave R1103 on T-0001 (D-05: General ECDLP).

For any `r, m, T, D ∈ ℕ`, if the trail-termination saturation threshold
`(m * D) ^ 2 ≥ r` holds, then trail-termination overhead alone forces:

1. `r ≤ (m * (T + D)) ^ 2` — the squared parallel elapsed bound dominates `r` once
   the saturation threshold is crossed, since `m * (T + D) ≥ m * D`; and
2. `D ≤ T + D` — elapsed time `T + D` is always at least the trail length `D`.

No collision-floor hypothesis is needed: the bound follows from the saturation
assumption alone, so parallelism beyond the saturation threshold yields no further
`o(√r)` total-work gain. -/

theorem ECDLP_R1103_H3 (r m T D : ℕ) (h_saturation : (m * D) ^ 2 ≥ r) :
    (r ≤ (m * (T + D)) ^ 2) ∧ (D ≤ T + D) := by
  have h₁ : r ≤ (m * (T + D)) ^ 2 := by
    have h₁₁ : r ≤ (m * D) ^ 2 := by omega
    have h₁₂ : (m * D) ^ 2 ≤ (m * (T + D)) ^ 2 := by
      have h₁₂₁ : (m * (T + D)) ^ 2 = (m * T) ^ 2 + 2 * (m * T) * (m * D) + (m * D) ^ 2 := by
        ring_nf
      rw [h₁₂₁]
      have h₁₂₂ : (m * D) ^ 2 ≤ (m * D) ^ 2 + (m * T) ^ 2 := by
        exact Nat.le_add_right ((m * D) ^ 2) ((m * T) ^ 2)
      have h₁₂₃ : (m * D) ^ 2 + (m * T) ^ 2 ≤ (m * D) ^ 2 + (m * T) ^ 2 + 2 * (m * T) * (m * D) := by
        exact Nat.le_add_right _ _
      have h₁₂₄ : (m * D) ^ 2 + (m * T) ^ 2 + 2 * (m * T) * (m * D) = (m * T) ^ 2 + 2 * (m * T) * (m * D) + (m * D) ^ 2 := by
        ring_nf
      calc
        (m * D) ^ 2 ≤ (m * D) ^ 2 + (m * T) ^ 2 := h₁₂₂
        _ ≤ (m * D) ^ 2 + (m * T) ^ 2 + 2 * (m * T) * (m * D) := h₁₂₃
        _ = (m * T) ^ 2 + 2 * (m * T) * (m * D) + (m * D) ^ 2 := h₁₂₄
    omega
  
  have h₂ : D ≤ T + D := by
    have h₂₁ : D ≤ D + T := Nat.le_add_right D T
    omega
  
  exact ⟨h₁, h₂⟩

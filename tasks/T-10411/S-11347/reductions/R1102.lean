import Mathlib
import Mathlib.Tactic

/-- ECDLP.R1102: Short-Interval Reduction, Multi-Interval Total-Work Conservation, and Full-Range Collapse -/

theorem ECDLP_R1102_H3 (L r C : ℕ) (h : C ^ 2 ≥ 4 * L) :
    (C ^ 2 < r → 4 * L < r) ∧ (4 * L ≥ r → C ^ 2 ≥ r) := by
  have h₁ : C ^ 2 < r → 4 * L < r := by
    intro h₂
    have h₃ : 4 * L ≤ C ^ 2 := by
      omega
    omega
  
  have h₂ : 4 * L ≥ r → C ^ 2 ≥ r := by
    intro h₃
    have h₄ : 4 * L ≤ C ^ 2 := by
      omega
    omega
  
  exact ⟨h₁, h₂⟩
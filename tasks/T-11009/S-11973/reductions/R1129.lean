import Mathlib

namespace ECDLP.R1129

/-- H3: Generic CDH-to-ECDLP Collapse.

Oracle branch: if r ≤ C_CDH², 1 ≤ Q_CDH, and Q_CDH * C_CDH ≤ W_tot,
then r ≤ W_tot² and Q_CDH² * r ≤ W_tot².

Auxiliary curve branch: if r ≤ B, B ≤ W_sub², and W_sub ≤ W_tot,
then r ≤ W_tot². -/
theorem H3_oracle
  (r C_CDH Q_CDH W_tot : ℕ)
  (h₁ : r ≤ C_CDH * C_CDH)
  (h₂ : 1 ≤ Q_CDH)
  (h₃ : Q_CDH * C_CDH ≤ W_tot) :
    r ≤ W_tot * W_tot ∧ Q_CDH * Q_CDH * r ≤ W_tot * W_tot := by
  have h₄ : 0 < Q_CDH := by linarith
  have h₅ : C_CDH = 0 ∨ 0 < C_CDH := by
    by_cases h : C_CDH = 0
    · exact Or.inl h
    · exact Or.inr (Nat.pos_of_ne_zero h)
  
  have h₆ : (Q_CDH * C_CDH) * (Q_CDH * C_CDH) ≤ W_tot * W_tot := by
    exact Nat.mul_le_mul h₃ h₃
  
  have h₇ : Q_CDH * Q_CDH * r ≤ (Q_CDH * C_CDH) * (Q_CDH * C_CDH) := by
    have h₈ : (Q_CDH * C_CDH) * (Q_CDH * C_CDH) = Q_CDH * Q_CDH * (C_CDH * C_CDH) := by ring
    have h₉ : Q_CDH * Q_CDH * r ≤ Q_CDH * Q_CDH * (C_CDH * C_CDH) := by
      exact Nat.mul_le_mul_left (Q_CDH * Q_CDH) h₁
    calc
      Q_CDH * Q_CDH * r ≤ Q_CDH * Q_CDH * (C_CDH * C_CDH) := h₉
      _ = (Q_CDH * C_CDH) * (Q_CDH * C_CDH) := by ring
  
  have h₈ : Q_CDH * Q_CDH * r ≤ W_tot * W_tot := by
    calc
      Q_CDH * Q_CDH * r ≤ (Q_CDH * C_CDH) * (Q_CDH * C_CDH) := h₇
      _ ≤ W_tot * W_tot := h₆
  
  have h₉ : r ≤ W_tot * W_tot := by
    have h₁₀ : r ≤ C_CDH * C_CDH := h₁
    have h₁₁ : C_CDH * C_CDH ≤ (Q_CDH * C_CDH) * (Q_CDH * C_CDH) := by
      cases h₅ with
      | inl h₅ =>
        -- Case C_CDH = 0
        simp [h₅] at h₁₀ ⊢
        <;> nlinarith
      | inr h₅ =>
        -- Case C_CDH > 0
        have h₁₃ : 1 ≤ Q_CDH := h₂
        have h₁₄ : 0 < C_CDH := h₅
        have h₁₅ : C_CDH ≤ Q_CDH * C_CDH := by nlinarith
        nlinarith
    have h₁₂ : (Q_CDH * C_CDH) * (Q_CDH * C_CDH) ≤ W_tot * W_tot := h₆
    calc
      r ≤ C_CDH * C_CDH := h₁₀
      _ ≤ (Q_CDH * C_CDH) * (Q_CDH * C_CDH) := h₁₁
      _ ≤ W_tot * W_tot := h₁₂
  
  exact ⟨h₉, h₈⟩

/-- Auxiliary curve branch of H3. -/
theorem H3_aux
  (r B W_sub W_tot : ℕ)
  (h₁ : r ≤ B)
  (h₂ : B ≤ W_sub * W_sub)
  (h₃ : W_sub ≤ W_tot) :
    r ≤ W_tot * W_tot := by
  have h₄ : r ≤ W_sub * W_sub := by
    calc
      r ≤ B := h₁
      _ ≤ W_sub * W_sub := h₂
  have h₅ : W_sub * W_sub ≤ W_tot * W_tot := by
    exact Nat.mul_le_mul h₃ h₃
  calc
    r ≤ W_sub * W_sub := h₄
    _ ≤ W_tot * W_tot := h₅

/-- H3: Disjunction of oracle and auxiliary curve collapse. -/
theorem H3
  (r C_CDH Q_CDH W_tot B W_sub : ℕ) :
    (r ≤ C_CDH * C_CDH ∧ 1 ≤ Q_CDH ∧ Q_CDH * C_CDH ≤ W_tot → r ≤ W_tot * W_tot ∧ Q_CDH * Q_CDH * r ≤ W_tot * W_tot) ∧
    (r ≤ B ∧ B ≤ W_sub * W_sub ∧ W_sub ≤ W_tot → r ≤ W_tot * W_tot) := by
  refine' ⟨_, _⟩
  · -- Oracle branch
    intro h
    exact H3_oracle r C_CDH Q_CDH W_tot h.1 h.2.1 h.2.2
  · -- Auxiliary curve branch
    intro h
    exact H3_aux r B W_sub W_tot h.1 h.2.1 h.2.2

/-- Main theorem for R1129. -/
theorem main
  (r C_CDH Q_CDH W_tot B W_sub : ℕ) :
    (r ≤ C_CDH * C_CDH ∧ 1 ≤ Q_CDH ∧ Q_CDH * C_CDH ≤ W_tot → r ≤ W_tot * W_tot ∧ Q_CDH * Q_CDH * r ≤ W_tot * W_tot) ∧
    (r ≤ B ∧ B ≤ W_sub * W_sub ∧ W_sub ≤ W_tot → r ≤ W_tot * W_tot) := by
  exact H3 r C_CDH Q_CDH W_tot B W_sub

-- Root-level alias for downstream reduction packaging.
theorem ECDLP_R1129_H3
  (r C_CDH Q_CDH W_tot B W_sub : ℕ) :
    (r ≤ C_CDH * C_CDH ∧ 1 ≤ Q_CDH ∧ Q_CDH * C_CDH ≤ W_tot → r ≤ W_tot * W_tot ∧ Q_CDH * Q_CDH * r ≤ W_tot * W_tot) ∧
    (r ≤ B ∧ B ≤ W_sub * W_sub ∧ W_sub ≤ W_tot → r ≤ W_tot * W_tot) := by
  exact main r C_CDH Q_CDH W_tot B W_sub

end ECDLP.R1129
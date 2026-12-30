/-- ECDLP.R1102.H3: Full-Range Collapse -/

theorem ECDLP_R1102_H3 (L r C : ℕ) (h : C * C ≥ 4 * L) :
    (C * C < r → 4 * L < r) ∧ (4 * L ≥ r → C * C ≥ r) := by
  have h₁ : C * C < r → 4 * L < r := by
    intro h₂
    have h₃ : 4 * L ≤ C * C := by
      -- Since C² ≥ 4L, we have 4L ≤ C²
      exact by
        -- Use the fact that h : C * C ≥ 4 * L implies 4 * L ≤ C * C
        omega
    have h₄ : 4 * L < r := by
      -- Since 4L ≤ C² < r, we have 4L < r
      omega
    exact h₄
  
  have h₂ : 4 * L ≥ r → C * C ≥ r := by
    intro h₃
    have h₄ : C * C ≥ 4 * L := by
      -- Given hypothesis
      exact h
    have h₅ : C * C ≥ r := by
      -- Since C² ≥ 4L ≥ r, we have C² ≥ r
      omega
    exact h₅
  
  exact ⟨h₁, h₂⟩
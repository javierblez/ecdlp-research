import Mathlib

open Nat

-- Floyd Cycle-Detection Overhead and Birthday Floor (ECDLP.R1109.H1)

theorem ECDLP_R1109_H1 {m l k r : ℕ} (hl : l ≥ 1) (hkm : k ≥ m) (hkl : k ≥ l)
  (hbirthday : (m + l) ^ 2 ≥ r) :
  2 * (3 * k) ≥ 3 * (m + l) ∧ 4 * (3 * k) ^ 2 ≥ 9 * r := by
  have h₁ : 2 * k ≥ m + l := by
    linarith
  
  have h₂ : 2 * (3 * k) ≥ 3 * (m + l) := by
    have h₂₁ : 2 * k ≥ m + l := h₁
    -- 3 * (2 * k) ≥ 3 * (m + l) from 2 * k ≥ m + l
    have h₂₂ : 3 * (2 * k) ≥ 3 * (m + l) := by
      -- Use the fact that if a ≤ b then c * a ≤ c * b
      have h₂₃ : m + l ≤ 2 * k := by linarith
      -- ∃ d, 2 * k = (m + l) + d
      have h₂₄ : ∃ d, 2 * k = (m + l) + d := Nat.exists_eq_add_of_le h₂₃
      rcases h₂₄ with ⟨d, hd⟩
      -- 2 * k = (m + l) + d
      -- 3 * (2 * k) = 3 * ((m + l) + d) = 3 * (m + l) + 3 * d ≥ 3 * (m + l)
      calc
        3 * (2 * k) = 3 * ((m + l) + d) := by rw [hd]
        _ = 3 * (m + l) + 3 * d := by ring
        _ ≥ 3 * (m + l) := by
          -- 3 * (m + l) ≤ 3 * (m + l) + 3 * d since 3 * d ≥ 0
          have h₂₅ : 0 ≤ 3 * d := by positivity
          -- Use the fact that x ≤ x + y when 0 ≤ y
          have h₂₆ : 3 * (m + l) ≤ 3 * (m + l) + 3 * d := by
            -- This follows from 0 ≤ 3 * d
            have h₂₇ : 0 ≤ 3 * d := by positivity
            -- x ≤ x + y is equivalent to 0 ≤ y
            -- We can use linarith with 0 ≤ 3 * d
            linarith
          linarith
    have h₂₃ : 2 * (3 * k) = 3 * (2 * k) := by ring
    linarith
  
  have h₃ : 4 * (3 * k) ^ 2 ≥ 9 * r := by
    have h₃₁ : 2 * k ≥ m + l := h₁
    have h₃₂ : (m + l) ^ 2 ≥ r := hbirthday
    -- (2 * k) ^ 2 ≥ (m + l) ^ 2 ≥ r
    have h₃₃ : (2 * k) ^ 2 ≥ (m + l) ^ 2 := by
      have h₃₄ : m + l ≤ 2 * k := by linarith
      -- (m + l) ^ 2 ≤ (2 * k) ^ 2
      -- (m + l) * (m + l) ≤ (2 * k) * (2 * k)
      have h₃₅ : (m + l) * (m + l) ≤ (2 * k) * (2 * k) := by
        -- Step 1: (m + l) * (m + l) ≤ (2 * k) * (m + l)
        have h₃₆ : (m + l) * (m + l) ≤ (2 * k) * (m + l) := by
          have h₃₇ : m + l ≤ 2 * k := h₃₄
          have h₃₈ : ∃ d, 2 * k = (m + l) + d := Nat.exists_eq_add_of_le h₃₇
          rcases h₃₈ with ⟨d, hd⟩
          calc
            (m + l) * (m + l) = (m + l) * (m + l) := rfl
            _ ≤ ((m + l) + d) * (m + l) := by
              -- (m + l) * (m + l) ≤ ((m + l) + d) * (m + l)
              -- = (m + l) * (m + l) + d * (m + l)
              -- Since d * (m + l) ≥ 0
              have h₃₉ : 0 ≤ d * (m + l) := by positivity
              -- (m + l) * (m + l) ≤ (m + l) * (m + l) + d * (m + l)
              have h₃₁₀ : (m + l) * (m + l) ≤ (m + l) * (m + l) + d * (m + l) := by
                linarith
              have h₃₁₁ : (m + l) * (m + l) + d * (m + l) = ((m + l) + d) * (m + l) := by ring
              linarith
            _ = (2 * k) * (m + l) := by rw [hd]
        -- Step 2: (2 * k) * (m + l) ≤ (2 * k) * (2 * k)
        have h₃₁₂ : (2 * k) * (m + l) ≤ (2 * k) * (2 * k) := by
          have h₃₁₃ : m + l ≤ 2 * k := h₃₄
          have h₃₁₄ : ∃ d, 2 * k = (m + l) + d := Nat.exists_eq_add_of_le h₃₁₃
          rcases h₃₁₄ with ⟨d, hd⟩
          calc
            (2 * k) * (m + l) = (2 * k) * (m + l) := rfl
            _ ≤ (2 * k) * ((m + l) + d) := by
              -- (2 * k) * (m + l) ≤ (2 * k) * ((m + l) + d)
              -- = (2 * k) * (m + l) + (2 * k) * d
              have h₃₁₅ : 0 ≤ d := by positivity
              have h₃₁₆ : 0 ≤ (2 * k) * d := by positivity
              -- (2 * k) * (m + l) ≤ (2 * k) * (m + l) + (2 * k) * d
              have h₃₁₇ : (2 * k) * (m + l) ≤ (2 * k) * (m + l) + (2 * k) * d := by
                linarith
              have h₃₁₈ : (2 * k) * (m + l) + (2 * k) * d = (2 * k) * ((m + l) + d) := by ring
              linarith
            _ = (2 * k) * (2 * k) := by rw [hd]
        linarith
      -- Convert to power notation
      have h₃₁₉ : (m + l) ^ 2 = (m + l) * (m + l) := by ring
      have h₃₂₀ : (2 * k) ^ 2 = (2 * k) * (2 * k) := by ring
      calc
        (m + l) ^ 2 = (m + l) * (m + l) := by rw [h₃₁₉]
        _ ≤ (2 * k) * (2 * k) := h₃₅
        _ = (2 * k) ^ 2 := by rw [h₃₂₀]
    have h₃₄ : (2 * k) ^ 2 ≥ r := by linarith
    -- 4 * (3 * k) ^ 2 = 36 * k ^ 2 = 9 * (2 * k) ^ 2 ≥ 9 * r
    have h₃₅ : 4 * (3 * k) ^ 2 = 9 * (2 * k) ^ 2 := by
      ring
    rw [h₃₅]
    have h₃₆ : 9 * (2 * k) ^ 2 ≥ 9 * r := by
      -- (2 * k) ^ 2 ≥ r → 9 * (2 * k) ^ 2 ≥ 9 * r
      have h₃₇ : r ≤ (2 * k) ^ 2 := by linarith
      have h₃₈ : ∃ d, (2 * k) ^ 2 = r + d := Nat.exists_eq_add_of_le h₃₇
      rcases h₃₈ with ⟨d, hd⟩
      calc
        9 * (2 * k) ^ 2 = 9 * (r + d) := by rw [hd]
        _ = 9 * r + 9 * d := by ring
        _ ≥ 9 * r := by
          -- 9 * r ≤ 9 * r + 9 * d since 9 * d ≥ 0
          have h₃₉ : 0 ≤ 9 * d := by positivity
          have h₃₁₀ : 9 * r ≤ 9 * r + 9 * d := by
            linarith
          linarith
    linarith
  
  exact ⟨h₂, h₃⟩

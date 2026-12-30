import Mathlib

theorem H3_main (q : ℕ) (hq : q ≥ 2) (d : ℕ) (hd : d = 1 ∨ d = 2 ∨ d = q ∨ d = 2 * q)
    (T1 T2 : ℕ) (hT1 : T1 * T1 ≥ d) (hT2 : d * T2 * T2 ≥ 2 * q) :
    T1 * T1 + T2 * T2 ≥ q + 1 := by
  have h₁ : d = 1 ∨ d = 2 ∨ d = q ∨ d = 2 * q := hd
  have h₂ : T1 * T1 + T2 * T2 ≥ q + 1 := by
    -- Case analysis on d
    have h₃ : d = 1 ∨ d = 2 ∨ d = q ∨ d = 2 * q := h₁
    rcases h₃ with (h₃ | h₃ | h₃ | h₃)
    · -- Case d = 1
      have h₄ : d = 1 := h₃
      have h₅ : T1 * T1 ≥ 1 := by
        rw [h₄] at hT1
        exact hT1
      have h₆ : T2 * T2 ≥ 2 * q := by
        have h₇ : 1 * T2 * T2 ≥ 2 * q := by
          rw [h₄] at hT2
          exact hT2
        norm_num at h₇ ⊢
        <;> nlinarith
      have h₇ : T1 * T1 + T2 * T2 ≥ 1 + 2 * q := by
        nlinarith
      have h₈ : 1 + 2 * q ≥ q + 1 := by
        have h₉ : q ≥ 2 := hq
        nlinarith
      nlinarith
    · -- Case d = 2
      have h₄ : d = 2 := h₃
      have h₅ : T1 * T1 ≥ 2 := by
        rw [h₄] at hT1
        exact hT1
      have h₆ : 2 * T2 * T2 ≥ 2 * q := by
        rw [h₄] at hT2
        exact hT2
      have h₇ : T2 * T2 ≥ q := by
        have h₈ : 2 * T2 * T2 = 2 * (T2 * T2) := by ring
        rw [h₈] at h₆
        have h₉ : 2 * (T2 * T2) ≥ 2 * q := h₆
        omega
      have h₈ : T1 * T1 + T2 * T2 ≥ 2 + q := by
        nlinarith
      have h₉ : 2 + q ≥ q + 1 := by
        nlinarith
      nlinarith
    · -- Case d = q
      have h₄ : d = q := h₃
      have h₅ : T1 * T1 ≥ q := by
        rw [h₄] at hT1
        exact hT1
      have h₆ : q * T2 * T2 ≥ 2 * q := by
        rw [h₄] at hT2
        exact hT2
      have h₇ : T2 * T2 ≥ 2 := by
        have h₈ : q * T2 * T2 = q * (T2 * T2) := by ring
        rw [h₈] at h₆
        have h₉ : q * (T2 * T2) ≥ 2 * q := h₆
        have h₁₀ : q > 0 := by linarith
        -- Prove T2 * T2 ≥ 2 by contradiction
        by_contra h
        have h₁₁ : T2 * T2 ≤ 1 := by omega
        have h₁₂ : q * (T2 * T2) ≤ q * 1 := by
          exact Nat.mul_le_mul_left q h₁₁
        have h₁₃ : q * 1 = q := by ring
        rw [h₁₃] at h₁₂
        have h₁₄ : q < 2 * q := by nlinarith
        omega
      have h₈ : T1 * T1 + T2 * T2 ≥ q + 2 := by
        nlinarith
      have h₉ : q + 2 ≥ q + 1 := by
        nlinarith
      nlinarith
    · -- Case d = 2 * q
      have h₄ : d = 2 * q := h₃
      have h₅ : T1 * T1 ≥ 2 * q := by
        rw [h₄] at hT1
        <;> ring_nf at hT1 ⊢ <;> nlinarith
      have h₆ : (2 * q) * T2 * T2 ≥ 2 * q := by
        rw [h₄] at hT2
        <;> ring_nf at hT2 ⊢ <;> nlinarith
      have h₇ : T1 * T1 + T2 * T2 ≥ 2 * q := by
        have h₈ : T2 * T2 ≥ 0 := by positivity
        nlinarith
      have h₈ : 2 * q ≥ q + 1 := by
        have h₉ : q ≥ 2 := hq
        nlinarith
      nlinarith
  exact h₂
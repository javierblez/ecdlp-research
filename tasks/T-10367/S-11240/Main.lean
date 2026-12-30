import Mathlib

namespace ECDLP.R1101

/-- H3: Safe-Prime Collapse Lemma
For safe prime r = 2q + 1 (q ≥ 2 prime), d ∈ {1, 2, q, 2q} dividing r - 1 = 2q,
if T₁² ≥ d and d·T₂² ≥ 2q, then T₁² + T₂² ≥ q + 1. -/
theorem H3 {q T₁ T₂ d : ℕ}
  (hq : q ≥ 2)
  (hd : d = 1 ∨ d = 2 ∨ d = q ∨ d = 2 * q)
  (hT₁ : T₁ * T₁ ≥ d)
  (hT₂ : d * (T₂ * T₂) ≥ 2 * q) :
  T₁ * T₁ + T₂ * T₂ ≥ q + 1 := by
  have h_main : T₁ * T₁ + T₂ * T₂ ≥ q + 1 := by
    have h₁ : d = 1 ∨ d = 2 ∨ d = q ∨ d = 2 * q := hd
    -- Case d = 1
    have h_case1 : d = 1 → T₁ * T₁ + T₂ * T₂ ≥ q + 1 := by
      intro h_d1
      have h₂ : T₁ * T₁ ≥ 1 := by
        have h₃ : T₁ * T₁ ≥ d := hT₁
        rw [h_d1] at h₃
        exact h₃
      have h₃ : 1 * (T₂ * T₂) ≥ 2 * q := by
        have h₄ : d * (T₂ * T₂) ≥ 2 * q := hT₂
        rw [h_d1] at h₄
        exact h₄
      have h₄ : T₂ * T₂ ≥ 2 * q := by
        simpa [mul_one] using h₃
      have h₅ : T₁ * T₁ + T₂ * T₂ ≥ 1 + 2 * q := by
        nlinarith
      have h₆ : 1 + 2 * q ≥ q + 1 := by
        have h₇ : q ≥ 2 := hq
        nlinarith
      nlinarith
    -- Case d = 2
    have h_case2 : d = 2 → T₁ * T₁ + T₂ * T₂ ≥ q + 1 := by
      intro h_d2
      have h₂ : T₁ * T₁ ≥ 2 := by
        have h₃ : T₁ * T₁ ≥ d := hT₁
        rw [h_d2] at h₃
        exact h₃
      have h₃ : 2 * (T₂ * T₂) ≥ 2 * q := by
        have h₄ : d * (T₂ * T₂) ≥ 2 * q := hT₂
        rw [h_d2] at h₄
        exact h₄
      have h₄ : T₂ * T₂ ≥ q := by
        have h₅ : 2 * (T₂ * T₂) ≥ 2 * q := h₃
        nlinarith
      have h₅ : T₁ * T₁ + T₂ * T₂ ≥ 2 + q := by
        nlinarith
      have h₆ : 2 + q ≥ q + 1 := by
        nlinarith
      nlinarith
    -- Case d = q
    have h_case3 : d = q → T₁ * T₁ + T₂ * T₂ ≥ q + 1 := by
      intro h_dq
      have h₂ : T₁ * T₁ ≥ q := by
        have h₃ : T₁ * T₁ ≥ d := hT₁
        rw [h_dq] at h₃
        exact h₃
      have h₃ : q * (T₂ * T₂) ≥ 2 * q := by
        have h₄ : d * (T₂ * T₂) ≥ 2 * q := hT₂
        rw [h_dq] at h₄
        exact h₄
      have h₄ : T₂ * T₂ ≥ 2 := by
        have h₅ : q * (T₂ * T₂) ≥ 2 * q := h₃
        have h₆ : q ≥ 2 := hq
        by_contra h
        have h₇ : T₂ * T₂ ≤ 1 := by
          omega
        have h₈ : q * (T₂ * T₂) ≤ q * 1 := by
          nlinarith
        have h₉ : q * (T₂ * T₂) < 2 * q := by
          have h₁₀ : q * 1 = q := by ring
          have h₁₁ : q < 2 * q := by nlinarith
          nlinarith
        nlinarith
      have h₅ : T₁ * T₁ + T₂ * T₂ ≥ q + 2 := by
        nlinarith
      have h₆ : q + 2 ≥ q + 1 := by
        nlinarith
      nlinarith
    -- Case d = 2 * q
    have h_case4 : d = 2 * q → T₁ * T₁ + T₂ * T₂ ≥ q + 1 := by
      intro h_d2q
      have h₂ : T₁ * T₁ ≥ 2 * q := by
        have h₃ : T₁ * T₁ ≥ d := hT₁
        rw [h_d2q] at h₃
        exact h₃
      have h₃ : (2 * q) * (T₂ * T₂) ≥ 2 * q := by
        have h₄ : d * (T₂ * T₂) ≥ 2 * q := hT₂
        rw [h_d2q] at h₄
        exact h₄
      have h₄ : T₂ * T₂ ≥ 1 := by
        have h₅ : (2 * q) * (T₂ * T₂) ≥ 2 * q := h₃
        have h₆ : q ≥ 2 := hq
        have h₇ : 2 * q > 0 := by nlinarith
        by_contra h
        have h₈ : T₂ * T₂ = 0 := by
          omega
        have h₉ : (2 * q) * (T₂ * T₂) = 0 := by
          simp [h₈]
        have h₁₀ : (2 * q) * (T₂ * T₂) < 2 * q := by
          have h₁₁ : 0 < 2 * q := by nlinarith
          nlinarith
        nlinarith
      have h₅ : T₁ * T₁ + T₂ * T₂ ≥ 2 * q + 1 := by
        nlinarith
      have h₆ : 2 * q + 1 ≥ q + 1 := by
        have h₇ : q ≥ 2 := hq
        nlinarith
      nlinarith
    -- Combine cases
    rcases h₁ with (h₁ | h₁ | h₁ | h₁) <;>
      (try { contradiction }) <;>
      (try { exact h_case1 h₁ }) <;>
      (try { exact h_case2 h₁ }) <;>
      (try { exact h_case3 h₁ }) <;>
      (try { exact h_case4 h₁ })
  exact h_main

end ECDLP.R1101
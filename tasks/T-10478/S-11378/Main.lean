import Mathlib
import Mathlib.Tactic

/-- ECDLP.R1104: Pohlig-Hellman Composite-Order Decomposition, Prime-Order Non-Splittability, and Cofactor-Stripping Separation Barrier. Prime-order CRT non-splittability barrier (ECDLP.R1104.H2): For a prime r ≥ 2, any factorization d₁ * d₂ = r with w₁² ≥ d₁ and w₂² ≥ d₂ forces d₁ + d₂ ≥ r + 1 and (w₁ + w₂)² ≥ r + 1 > r. -/
theorem ECDLP_R1104_H2 (r d₁ d₂ w₁ w₂ : ℕ)
  (hr : Nat.Prime r)
  (h_factor : d₁ * d₂ = r)
  (h_w₁ : w₁ * w₁ ≥ d₁)
  (h_w₂ : w₂ * w₂ ≥ d₂) :
  d₁ + d₂ ≥ r + 1 ∧ (w₁ + w₂) * (w₁ + w₂) ≥ r + 1 := by
  have h₁ : d₁ = 1 ∧ d₂ = r ∨ d₁ = r ∧ d₂ = 1 := by
    have h₂ : d₁ ∣ r := by
      use d₂
      <;> linarith
    have h₃ : d₁ = 1 ∨ d₁ = r := by
      have h₄ := Nat.Prime.eq_one_or_self_of_dvd hr d₁ h₂
      tauto
    cases h₃ with
    | inl h₃ =>
      have h₄ : d₁ = 1 := h₃
      have h₅ : d₂ = r := by
        have h₆ : d₁ * d₂ = r := h_factor
        rw [h₄] at h₆
        nlinarith
      exact Or.inl ⟨h₄, h₅⟩
    | inr h₃ =>
      have h₄ : d₁ = r := h₃
      have h₅ : d₂ = 1 := by
        have h₆ : d₁ * d₂ = r := h_factor
        rw [h₄] at h₆
        have h₇ : r > 0 := Nat.Prime.pos hr
        nlinarith
      exact Or.inr ⟨h₄, h₅⟩
  
  have h₂ : d₁ + d₂ = r + 1 := by
    cases h₁ with
    | inl h₁ =>
      have h₃ : d₁ = 1 := h₁.1
      have h₄ : d₂ = r := h₁.2
      rw [h₃, h₄]
      <;> have h₅ : r ≥ 2 := Nat.Prime.two_le hr
      <;> omega
    | inr h₁ =>
      have h₃ : d₁ = r := h₁.1
      have h₄ : d₂ = 1 := h₁.2
      rw [h₃, h₄]
      <;> have h₅ : r ≥ 2 := Nat.Prime.two_le hr
      <;> omega
  
  have h₃ : d₁ + d₂ ≥ r + 1 := by
    linarith
  
  have h₄ : (w₁ + w₂) * (w₁ + w₂) ≥ r + 1 := by
    have h₅ : (w₁ + w₂) * (w₁ + w₂) = w₁ * w₁ + w₂ * w₂ + 2 * (w₁ * w₂) := by
      ring
      <;>
      (try omega) <;>
      (try nlinarith)
    rw [h₅]
    have h₆ : w₁ * w₁ ≥ d₁ := h_w₁
    have h₇ : w₂ * w₂ ≥ d₂ := h_w₂
    have h₈ : w₁ * w₁ + w₂ * w₂ ≥ d₁ + d₂ := by
      omega
    have h₉ : d₁ + d₂ = r + 1 := h₂
    have h₁₀ : w₁ * w₁ + w₂ * w₂ ≥ r + 1 := by
      omega
    have h₁₁ : 2 * (w₁ * w₂) ≥ 0 := by positivity
    have h₁₂ : w₁ * w₁ + w₂ * w₂ + 2 * (w₁ * w₂) ≥ r + 1 := by
      omega
    omega
  
  exact ⟨h₃, h₄⟩
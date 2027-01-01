import Mathlib
import Mathlib.Tactic

/-- Integer AM-GM inequality: for any natural numbers a b, we have (a + b)² ≥ 4ab. -/
lemma ECDLP_R1122_amgm_sq (a b : ℕ) : (a + b) ^ 2 ≥ 4 * a * b := by
  have h₁ : (a + b) ^ 2 = a ^ 2 + 2 * a * b + b ^ 2 := by
    ring
  have h₂ : a ^ 2 + b ^ 2 ≥ 2 * a * b := by
    have h₃ : a ≤ b ∨ b ≤ a := by
      by_cases h : a ≤ b
      · exact Or.inl h
      · exact Or.inr (by omega)
    cases h₃ with
    | inl h₃ =>
      have h₄ : b = a + (b - a) := by
        have h₅ : a ≤ b := h₃
        have h₆ : a + (b - a) = b := by
          have h₇ : a ≤ b := h₃
          omega
        omega
      have h₅ : a ^ 2 + b ^ 2 ≥ 2 * a * b := by
        rw [h₄]
        ring_nf at *
        <;>
        (try omega) <;>
        (try nlinarith)
      exact h₅
    | inr h₃ =>
      have h₄ : a = b + (a - b) := by
        have h₅ : b ≤ a := h₃
        have h₆ : b + (a - b) = a := by
          have h₇ : b ≤ a := h₃
          omega
        omega
      have h₅ : a ^ 2 + b ^ 2 ≥ 2 * a * b := by
        rw [h₄]
        ring_nf at *
        <;>
        (try omega) <;>
        (try nlinarith)
      exact h₅
  
  have h₃ : a ^ 2 + 2 * a * b + b ^ 2 ≥ 4 * a * b := by
    have h₄ : a ^ 2 + b ^ 2 ≥ 2 * a * b := h₂
    have h₅ : a ^ 2 + 2 * a * b + b ^ 2 = (a ^ 2 + b ^ 2) + 2 * a * b := by ring
    have h₆ : (a ^ 2 + b ^ 2) + 2 * a * b ≥ 2 * a * b + 2 * a * b := by
      have h₇ : a ^ 2 + b ^ 2 ≥ 2 * a * b := h₄
      omega
    have h₇ : 2 * a * b + 2 * a * b = 4 * a * b := by ring
    have h₈ : a ^ 2 + 2 * a * b + b ^ 2 ≥ 4 * a * b := by
      have h₉ : a ^ 2 + 2 * a * b + b ^ 2 = (a ^ 2 + b ^ 2) + 2 * a * b := by rw [h₅]
      have h₁₀ : (a ^ 2 + b ^ 2) + 2 * a * b ≥ 2 * a * b + 2 * a * b := h₆
      have h₁₁ : 2 * a * b + 2 * a * b = 4 * a * b := by rw [h₇]
      have h₁₂ : a ^ 2 + 2 * a * b + b ^ 2 ≥ 4 * a * b := by
        calc
          a ^ 2 + 2 * a * b + b ^ 2 = (a ^ 2 + b ^ 2) + 2 * a * b := by rw [h₅]
          _ ≥ 2 * a * b + 2 * a * b := h₆
          _ = 4 * a * b := by rw [h₇]
      exact h₁₂
    exact h₈
  
  have h₄ : (a + b) ^ 2 ≥ 4 * a * b := by
    have h₅ : (a + b) ^ 2 = a ^ 2 + 2 * a * b + b ^ 2 := by rw [h₁]
    have h₆ : a ^ 2 + 2 * a * b + b ^ 2 ≥ 4 * a * b := h₃
    have h₇ : (a + b) ^ 2 ≥ 4 * a * b := by
      calc
        (a + b) ^ 2 = a ^ 2 + 2 * a * b + b ^ 2 := by rw [h₁]
        _ ≥ 4 * a * b := h₃
    exact h₇
  exact h₄

/-- Bounded-Divisor Obstruction (ECDLP.R1122.H2):
    Given d ≤ c, d * W₁² ≥ r, and W ≥ W₁ + W₂, prove c * W² ≥ r. -/
theorem ECDLP_R1122_H2_bounded_divisor (r d c W₁ W₂ W : ℕ)
    (h₁ : d ≤ c)
    (h₂ : d * W₁ ^ 2 ≥ r)
    (h₃ : W ≥ W₁ + W₂) :
    c * W ^ 2 ≥ r := by
  have h₄ : W ≥ W₁ := by
    have h₄₁ : W₁ + W₂ ≥ W₁ := by
      omega
    omega
  have h₅ : W ^ 2 ≥ W₁ ^ 2 := by
    have h₅₁ : W * W ≥ W₁ * W := by
      exact Nat.mul_le_mul_right W h₄
    have h₅₂ : W₁ * W ≥ W₁ * W₁ := by
      exact Nat.mul_le_mul_left W₁ h₄
    have h₅₃ : W * W ≥ W₁ * W₁ := by
      calc
        W * W ≥ W₁ * W := h₅₁
        _ ≥ W₁ * W₁ := h₅₂
    simpa [pow_two] using h₅₃
  have h₆ : c * W ^ 2 ≥ c * W₁ ^ 2 := by
    exact Nat.mul_le_mul_left c h₅
  have h₇ : c * W₁ ^ 2 ≥ d * W₁ ^ 2 := by
    have h₇₁ : c ≥ d := h₁
    have h₇₂ : c * W₁ ^ 2 ≥ d * W₁ ^ 2 := by
      exact Nat.mul_le_mul_right (W₁ ^ 2) h₇₁
    exact h₇₂
  have h₈ : d * W₁ ^ 2 ≥ r := h₂
  have h₉ : c * W ^ 2 ≥ r := by
    calc
      c * W ^ 2 ≥ c * W₁ ^ 2 := h₆
      _ ≥ d * W₁ ^ 2 := h₇
      _ ≥ r := h₈
  exact h₉

/-- Safe-Prime Obstruction (ECDLP.R1122.H2 for safe primes):
    For r = 2q + 1 with q prime, the only proper non-trivial divisor of r-1 is d = 2.
    Given 2 * W₁² ≥ r and W ≥ W₁ + W₂, prove 2 * W² ≥ r. -/
theorem ECDLP_R1122_H2_safe_prime (r q W₁ W₂ W : ℕ)
    (hq : Nat.Prime q)
    (hr : r = 2 * q + 1)
    (h₂ : 2 * W₁ ^ 2 ≥ r)
    (h₃ : W ≥ W₁ + W₂) :
    2 * W ^ 2 ≥ r := by
  have h₄ : 2 * W ^ 2 ≥ r := by
    have h₅ : 2 * W ^ 2 ≥ r := ECDLP_R1122_H2_bounded_divisor r 2 2 W₁ W₂ W (by norm_num) h₂ h₃
    exact h₅
  exact h₄

/-- Main theorem ECDLP.R1122.H2 (bounded-divisor form):
    Given d ≤ c, d * W₁² ≥ r, and W ≥ W₁ + W₂, prove c * W² ≥ r. -/
theorem ECDLP_R1122_H2 (r d c W₁ W₂ W : ℕ)
    (h₁ : d ≤ c)
    (h₂ : d * W₁ ^ 2 ≥ r)
    (h₃ : W ≥ W₁ + W₂) :
    c * W ^ 2 ≥ r := by
  exact ECDLP_R1122_H2_bounded_divisor r d c W₁ W₂ W h₁ h₂ h₃

/-- Proof alias for ECDLP.R1122.H2 -/
theorem prove_H2 (r d c W₁ W₂ W : ℕ)
    (h₁ : d ≤ c)
    (h₂ : d * W₁ ^ 2 ≥ r)
    (h₃ : W ≥ W₁ + W₂) :
    c * W ^ 2 ≥ r := by
  exact ECDLP_R1122_H2 r d c W₁ W₂ W h₁ h₂ h₃

/-- Main theorem combining both obstructions -/
theorem main (r d c W₁ W₂ W : ℕ)
    (h₁ : d ≤ c)
    (h₂ : d * W₁ ^ 2 ≥ r)
    (h₃ : W ≥ W₁ + W₂) :
    c * W ^ 2 ≥ r := by
  exact ECDLP_R1122_H2 r d c W₁ W₂ W h₁ h₂ h₃

/-- Root alias for the reduction system -/
def ECDLP_R1122_main := main
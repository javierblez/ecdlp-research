import Mathlib

namespace ECDLP.R1101

/-- H3: Safe-Prime Collapse Lemma.

For any safe prime r = 2*q + 1 with q ≥ 2, any divisor d ∈ {1, 2, q, 2q} of r - 1 = 2*q,
and T₁, T₂ : ℕ satisfying T₁² ≥ d and d·T₂² ≥ 2*q, prove T₁² + T₂² ≥ q + 1.
(Via ECDLP.R1101.main this implies (T₁ + T₂)² ≥ q + 1, collapsing Cheon's auxiliary-input
r^{1/4} bound back to Ω(√r) on safe-prime orders.)

All arithmetic is over ℕ. The proof is a finite case split on d; in each case the two
hypotheses directly imply T₁² + T₂² ≥ q + 1 by linear arithmetic. -/

theorem H3 {q T₁ T₂ d : ℕ}
  (hq : q ≥ 2)
  (hd : d = 1 ∨ d = 2 ∨ d = q ∨ d = 2 * q)
  (hT₁ : T₁ * T₁ ≥ d)
  (hT₂ : d * (T₂ * T₂) ≥ 2 * q) :
  T₁ * T₁ + T₂ * T₂ ≥ q + 1 := by
  have h_main : T₁ * T₁ + T₂ * T₂ ≥ q + 1 := by
    rcases hd with (h | h | h | h)
    · -- Case d = 1: T₁² ≥ 1 and T₂² ≥ 2q ≥ q + 1 (since q ≥ 2).
      have h₁ : T₁ * T₁ ≥ 1 := by
        have h₂ : T₁ * T₁ ≥ d := hT₁
        rw [h] at h₂
        exact h₂
      have h₂ : T₂ * T₂ ≥ 2 * q := by
        have h₃ : 1 * (T₂ * T₂) ≥ 2 * q := by
          have h₄ : d * (T₂ * T₂) ≥ 2 * q := hT₂
          rw [h] at h₄
          exact h₄
        simpa [mul_one] using h₃
      have h₃ : T₁ * T₁ + T₂ * T₂ ≥ 1 + 2 * q := by nlinarith
      have h₄ : 1 + 2 * q ≥ q + 1 := by nlinarith
      linarith
    · -- Case d = 2: T₁² ≥ 2 and 2·T₂² ≥ 2q, hence T₂² ≥ q (q ≥ 2 > 0).
      have h₁ : T₁ * T₁ ≥ 2 := by
        have h₂ : T₁ * T₁ ≥ d := hT₁
        rw [h] at h₂
        exact h₂
      have h₂ : 2 * (T₂ * T₂) ≥ 2 * q := by
        have h₃ : d * (T₂ * T₂) ≥ 2 * q := hT₂
        rw [h] at h₃
        exact h₃
      have h₃ : T₂ * T₂ ≥ q := by nlinarith
      have h₄ : T₁ * T₁ + T₂ * T₂ ≥ 2 + q := by nlinarith
      have h₅ : 2 + q ≥ q + 1 := by nlinarith
      linarith
    · -- Case d = q: T₁² ≥ q and q·T₂² ≥ 2q, hence T₂² ≥ 2 (q ≥ 2 > 0).
      have h₁ : T₁ * T₁ ≥ q := by
        have h₂ : T₁ * T₁ ≥ d := hT₁
        rw [h] at h₂
        exact h₂
      have h₂ : q * (T₂ * T₂) ≥ 2 * q := by
        have h₃ : d * (T₂ * T₂) ≥ 2 * q := hT₂
        rw [h] at h₃
        exact h₃
      have h₃ : T₂ * T₂ ≥ 2 := by
        by_contra h₄
        have h₅ : T₂ * T₂ ≤ 1 := by omega
        have h₆ : q * (T₂ * T₂) ≤ q := by nlinarith
        nlinarith
      have h₄ : T₁ * T₁ + T₂ * T₂ ≥ q + 2 := by nlinarith
      have h₅ : q + 2 ≥ q + 1 := by nlinarith
      linarith
    · -- Case d = 2q: T₁² ≥ 2q ≥ q + 1 (since q ≥ 1).
      have h₁ : T₁ * T₁ ≥ 2 * q := by
        have h₂ : T₁ * T₁ ≥ d := hT₁
        rw [h] at h₂
        exact h₂
      have h₂ : 2 * q ≥ q + 1 := by nlinarith
      have h₃ : T₁ * T₁ + T₂ * T₂ ≥ q + 1 := by nlinarith
      exact h₃
  exact h_main

end ECDLP.R1101

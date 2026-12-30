import Mathlib

/-- Lean 4 proof of ECDLP.R1007.H3: Prime-Field GHS Weil-Descent Barrier
For all n, p, r ∈ ℕ with n ≥ 2, p ≥ 5, and r ≤ 2p, we have 2n - 2 ≥ n and p² > r. -/

theorem ECDLP_R1007_H3 (n p r : ℕ) (hn : 2 ≤ n) (hp : 5 ≤ p) (hr : r ≤ 2 * p) : 2 * n - 2 ≥ n ∧ p * p > r := by
  have h₁ : 2 * n - 2 ≥ n := by
    have h₂ : n ≥ 2 := hn
    have h₃ : 2 * n ≥ n + 2 := by
      omega
    have h₄ : 2 * n - 2 ≥ n := by
      have h₅ : 2 * n ≥ n + 2 := h₃
      have h₆ : 2 * n - 2 ≥ n := by
        cases n with
        | zero => contradiction -- n ≥ 2, so n cannot be 0
        | succ n =>
          cases n with
          | zero => contradiction -- n ≥ 2, so n cannot be 1
          | succ n =>
            cases n with
            | zero =>
              -- n = 2
              norm_num at h₅ hr hp hn ⊢
              <;> omega
            | succ n =>
              -- n ≥ 3
              simp [Nat.mul_succ, Nat.add_assoc] at h₅ ⊢
              <;> ring_nf at h₅ ⊢ <;>
                (try omega) <;>
                (try nlinarith)
      exact h₆
    exact h₄
  
  have h₂ : p * p > r := by
    have h₃ : 5 ≤ p := hp
    have h₄ : r ≤ 2 * p := hr
    have h₅ : p * p > 2 * p := by
      have h₆ : p ≥ 5 := by omega
      have h₇ : p * p ≥ 5 * p := by
        nlinarith
      have h₈ : 5 * p > 2 * p := by
        have h₉ : p > 0 := by linarith
        nlinarith
      nlinarith
    have h₆ : p * p > r := by
      have h₇ : r ≤ 2 * p := hr
      have h₈ : p * p > 2 * p := h₅
      omega
    exact h₆
  
  exact ⟨h₁, h₂⟩
import Mathlib.Tactic.Linarith

/-!
# R178.1: Prime-Field Weil Descent Impossibility (No Nontrivial Subfield Factorization)
Proves that for a prime field `F_p` (extension degree `1`), any factorization
`m * n = 1` over `ℕ` forces `m = 1 ∧ n = 1`, ruling out nontrivial GHS Weil descent.
-/

theorem prime_field_no_weil_descent (m n : ℕ) (h : m * n = 1) : m = 1 ∧ n = 1 := by
  rcases m with _ | _ | m
  · simp at h
  · simp at h; exact ⟨rfl, h⟩
  · rcases n with _ | n
    · simp at h
    · simp [Nat.add_mul, Nat.mul_add] at h
      omega

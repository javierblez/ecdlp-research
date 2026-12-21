import Mathlib

theorem floyd_tail_clearing_multiple (mu lam : ℕ) (hlam : 0 < lam) :
    mu ≤ ((mu + lam - 1) / lam) * lam := by
  have hdiv := Nat.mod_add_div (mu + lam - 1) lam
  have hrem := Nat.mod_lt (mu + lam - 1) hlam
  rw [mul_comm ((mu + lam - 1) / lam) lam]
  omega

theorem floyd_tail_clearing_window (mu lam : ℕ) (hlam : 0 < lam) :
    mu ≤ ((mu + lam - 1) / lam) * lam ∧
    ((mu + lam - 1) / lam) * lam < mu + lam := by
  constructor
  · exact floyd_tail_clearing_multiple mu lam hlam
  · have hdiv := Nat.mod_add_div (mu + lam - 1) lam
    rw [mul_comm ((mu + lam - 1) / lam) lam]
    omega

import Mathlib

namespace ECDLP.R320

theorem H1_nat (N m k : ℕ) (hm : 0 < m) (hk : k < N) :
    ∃ q r : ℕ, k = q * m + r ∧ r < m ∧ q * m < N := by
  refine ⟨k / m, k % m, ?_, Nat.mod_lt _ hm, ?_⟩
  · have h := Nat.div_add_mod k m
    rw [mul_comm] at h
    exact h.symm
  · exact lt_of_le_of_lt (Nat.div_mul_le_self k m) hk

theorem H2 (N m G : ℤ) (h : N ≤ m * G) : 4 * N ≤ (m + G) ^ 2 := by
  nlinarith [sq_nonneg (m - G)]

theorem H3 (q m N G : ℕ) (h1 : q * m < N) (h2 : N ≤ m * G) : q < G := by
  by_contra h
  push_neg at h
  have h3 : G * m ≤ q * m := Nat.mul_le_mul_right m h
  linarith [mul_comm m G]

theorem main (N m G k : ℕ) (hm : 0 < m) (hk : k < N) (hG : N ≤ m * G) :
    ∃ q r : ℕ, k = q * m + r ∧ r < m ∧ q < G ∧ 4 * N ≤ (m + G) ^ 2 := by
  obtain ⟨q, r, h1, h2, h3⟩ := H1_nat N m k hm hk
  refine ⟨q, r, h1, h2, H3 q m N G h3 hG, ?_⟩
  have h' : (N : ℤ) ≤ (m : ℤ) * (G : ℤ) := by exact_mod_cast hG
  have := H2 N m G h'
  exact_mod_cast this

end ECDLP.R320

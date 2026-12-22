import Mathlib

namespace ECDLP.R320

theorem H1_nat (N m k : ℕ) (hm : 0 < m) (hk : k < N) :
    ∃ q r : ℕ, k = q * m + r ∧ r < m ∧ q * m < N := by
  refine ⟨k / m, k % m, ?_, Nat.mod_lt _ hm, ?_⟩
  · have h := Nat.div_add_mod k m
    rw [mul_comm] at h
    exact h.symm
  · exact lt_of_le_of_lt (Nat.div_mul_le_self k m) hk

theorem H1 {G : Type*} [AddCommGroup G] (P Q : G) (N m k : ℕ) (hm : 0 < m) (hk : k < N)
    (hQ : Q = k • P) :
    ∃ q r : ℕ, k = q * m + r ∧ r < m ∧ q * m < N ∧ Q - q • (m • P) = r • P := by
  obtain ⟨q, r, h1, h2, h3⟩ := H1_nat N m k hm hk
  refine ⟨q, r, h1, h2, h3, ?_⟩
  rw [hQ, h1, add_nsmul, mul_smul]
  abel

end ECDLP.R320

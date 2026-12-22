import Mathlib

namespace ECDLP.R322

/-- Multiplicative exponent-transfer identity in any commutative monoid. -/
theorem H1 {M : Type*} [CommMonoid M] (g : M) (a b : ℕ) :
    (g ^ a) ^ b = g ^ (a * b) ∧ (g ^ b) ^ a = g ^ (a * b) := by
  constructor
  · rw [pow_mul]
  · have h : (g ^ b) ^ a = g ^ (b * a) := by rw [pow_mul]
    rw [Nat.mul_comm b a] at h
    exact h

/-- Embedding degree k = 2 divisibility: (p + 1) divides p^2 - 1. -/
theorem H2 (p : ℕ) : (p + 1) ∣ (p ^ 2 - 1) := by
  rcases p with _ | _ | n
  · norm_num
  · norm_num
  · use n + 1
    have hle : 1 ≤ (n + 2) ^ 2 := by
      have hpos : 0 < (n + 2) ^ 2 := by positivity
      exact hpos
    rw [Nat.sub_eq_iff_eq_add hle]
    ring

/-- Embedding degree k = 3 divisibility: p^2 + p + 1 divides p^3 - 1. -/
theorem H3 (p : ℕ) : (p ^ 2 + p + 1) ∣ (p ^ 3 - 1) := by
  rcases p with _ | _ | n
  · norm_num
  · norm_num
  · use n + 1
    have hle : 1 ≤ (n + 2) ^ 3 := by
      have hpos : 0 < (n + 2) ^ 3 := by positivity
      exact hpos
    rw [Nat.sub_eq_iff_eq_add hle]
    ring

/-- Full R322 synthesis: exponent transfer plus k = 2 and k = 3
embedding-degree divisibility. -/
theorem main :
    (∀ {M : Type*} [CommMonoid M] (g : M) (a b : ℕ),
      (g ^ a) ^ b = g ^ (a * b) ∧ (g ^ b) ^ a = g ^ (a * b)) ∧
    (∀ p : ℕ, (p + 1) ∣ (p ^ 2 - 1)) ∧
    (∀ p : ℕ, (p ^ 2 + p + 1) ∣ (p ^ 3 - 1)) := by
  refine ⟨?_, H2, H3⟩
  intro M _ g a b
  exact H1 g a b

end ECDLP.R322

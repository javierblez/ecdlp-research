import Mathlib.Tactic

namespace ECDLP.R334Survey

/-- If no exponent `1 ≤ k ≤ B` has `p^k ≡ 1 (mod r)`, then any positive
exponent `K` with `p^K ≡ 1 (mod r)` must satisfy `B < K`. This is the exact
certificate underlying the `k > 10^4` checks for secp256k1 and P-256. -/
theorem embedding_lower_bound (p r B K : ℕ)
    (hchecked : ∀ k : ℕ, 1 ≤ k → k ≤ B → p ^ k % r ≠ 1)
    (hKpos : 0 < K) (hK : p ^ K % r = 1) : B < K := by
  by_contra hle
  have hle' : K ≤ B := Nat.le_of_not_lt hle
  exact hchecked K hKpos hle' hK

/-- Order-difference closure: if `p^a ≡ 1` and `p^b ≡ 1 (mod r)` for
`a ≤ b`, then `p^(b-a) ≡ 1 (mod r)` (in `ZMod r` for prime `r`). -/
theorem embedding_power_difference' (p a b r : ℕ) [Fact (Nat.Prime r)]
    (hab : a ≤ b) (ha : (p : ZMod r) ^ a = 1)
    (hb : (p : ZMod r) ^ b = 1) :
    (p : ZMod r) ^ (b - a) = 1 := by
  have hsplit : (p : ZMod r) ^ b = (p : ZMod r) ^ a * (p : ZMod r) ^ (b - a) := by
    rw [← pow_add, Nat.add_sub_of_le hab]
  rw [ha, hb, one_mul] at hsplit
  exact hsplit.symm

/-- Multiplicative-order divisibility package: `embedding_lower_bound`
together with the exponent-difference closure law. -/
theorem main (p r B K a b : ℕ) [Fact (Nat.Prime r)]
    (hchecked : ∀ k : ℕ, 1 ≤ k → k ≤ B → p ^ k % r ≠ 1)
    (hKpos : 0 < K) (hK : p ^ K % r = 1)
    (hab : a ≤ b) (ha : (p : ZMod r) ^ a = 1)
    (hb : (p : ZMod r) ^ b = 1) :
    (B < K) ∧ ((p : ZMod r) ^ (b - a) = 1) := by
  exact ⟨embedding_lower_bound p r B K hchecked hKpos hK,
    embedding_power_difference' p a b r hab ha hb⟩

end ECDLP.R334Survey

import Mathlib.Tactic

/-!
# Diffie-Hellman, Paillier Homomorphism, Feldman VSS, and Ring-LWE/NTRU Identities

Five public-key cryptography and lattice-cryptography theorems:
1. Diffie-Hellman shared-secret commutativity (g^a)^b = (g^b)^a in any Monoid.
2. Paillier additive homomorphism: (1 + m1*n)*(1 + m2*n) = 1 + (m1 + m2)*n (mod n^2).
3. Paillier binomial identity (1 + n)^m = 1 + m*n (mod n^2) by induction on m.
4. Feldman verifiable secret sharing homomorphism g^{s + a*x} = g^s * (g^a)^x.
5. NTRU/Ring-LWE negacyclic polynomial ring relation X^4 + 1 = 0 implies X^8 = 1.
-/

namespace J0DiffieHellmanPaillierFeldmanNTRU

/-- Diffie-Hellman key exchange commutativity in any monoid. -/
theorem diffie_hellman_comm {M : Type*} [Monoid M] (g : M) (a b : ℕ) :
    (g ^ a) ^ b = (g ^ b) ^ a := by
  rw [← pow_mul, ← pow_mul, mul_comm]

/-- Paillier multiplicative-to-additive homomorphism modulo n^2. -/
theorem paillier_additive_mod_nsq (n m1 m2 : ℤ) :
    (1 + m1 * n) * (1 + m2 * n) ≡ 1 + (m1 + m2) * n [ZMOD n ^ 2] := by
  rw [Int.modEq_iff_dvd]
  exact ⟨-m1 * m2, by ring⟩

/-- Paillier binomial base identity: (1 + n)^m = 1 + m*n mod n^2 for all m : Nat. -/
theorem paillier_binomial_mod_nsq (n : ℤ) (m : ℕ) :
    (1 + n) ^ m ≡ 1 + (m : ℤ) * n [ZMOD n ^ 2] := by
  induction m with
  | zero => simp [Int.ModEq]
  | succ k ih =>
    have hmul : (1 + n) ^ k * (1 + n) ≡ (1 + (k : ℤ) * n) * (1 + n) [ZMOD n ^ 2] :=
      ih.mul_right (1 + n)
    have hstep : (1 + (k : ℤ) * n) * (1 + n) ≡ 1 + ((k + 1 : ℕ) : ℤ) * n [ZMOD n ^ 2] := by
      rw [Int.modEq_iff_dvd]
      exact ⟨-(k : ℤ), by push_cast; ring⟩
    simpa [pow_succ] using hmul.trans hstep

/-- Feldman VSS share verification homomorphism g^(s + a*x) = g^s * (g^a)^x. -/
theorem feldman_vss_verification {M : Type*} [Monoid M] (g : M) (s a x : ℕ) :
    g ^ (s + a * x) = g ^ s * (g ^ a) ^ x := by
  rw [pow_add, pow_mul]

/-- Ring-LWE / NTRU negacyclic quotient X^4 = -1 implies X^8 = 1 and X^5 = -X. -/
theorem ring_lwe_negacyclic_order {R : Type*} [CommRing R] (x : R) (hx : x ^ 4 + 1 = 0) :
    x ^ 8 = 1 ∧ x ^ 5 = -x ∧ x ^ 4 = -1 := by
  have hx4 : x ^ 4 = -1 := by linear_combination hx
  refine ⟨?_, ?_, hx4⟩
  · calc x ^ 8 = (x ^ 4) ^ 2 := by ring
      _ = (-1) ^ 2 := by rw [hx4]
      _ = 1 := by ring
  · calc x ^ 5 = x ^ 4 * x := by ring
      _ = -1 * x := by rw [hx4]
      _ = -x := by ring

end J0DiffieHellmanPaillierFeldmanNTRU

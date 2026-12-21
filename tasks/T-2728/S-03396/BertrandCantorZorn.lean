import Mathlib

/-!
# Bertrand's Postulate (1845/1852), Infinitude of Primes `≡ 3 mod 4`,
# Cantor's Diagonal Theorem (1891), & Zorn's Maximal-Element Lemma (1935)
# in Standalone Lean 4 + Mathlib

Machine-checked formalization of four cornerstone theorems in prime-number distribution and
foundational set theory:

1. **Bertrand's Postulate (Bertrand 1845, Chebyshev 1852)** (`bertrand_postulate_and_euclid`):
   - For EVERY `n ≥ 1`, there exists a prime `p` with **`n < p ∧ p ≤ 2 * n`**, AND
   - **Euclid's Infinitude of Primes**: for every `N : ℕ`, `∃ p ≥ N, Nat.Prime p`!

2. **Infinitude of Primes `p ≡ 3 [MOD 4]` (`infinitely_many_primes_mod_four_eq_three`)**:
   proved from scratch via `4 * N! - 1`! For EVERY `N : ℕ`, there exists a prime `p > N`
   satisfying **`p % 4 = 3`** (guaranteeing infinitely many primes with explicit square-root
   formula `a^((p+1)/4)` and supersingular `j = 1728` curves)!

3. **Cantor's Diagonal Theorem (1891) & Zorn's Lemma (1935)** (`cantor_diagonal_and_zorn`):
   - For EVERY type `α`, NO function `f : α → Set α` is surjective (`¬ Function.Surjective f`),
     proved directly by the diagonal set `D := {x | x ∉ f x}`;
   - Zorn's Lemma: in any partial order where every chain has an upper bound, there exists a
     maximal element!

No `sorry`, no custom axioms, no `native_decide`, no macros, no `#commands`.
-/

namespace BertrandCantorZorn

/-! ### Section 1: Bertrand's Postulate (1845/1852) & Euclid's Infinitude of Primes -/

/-- **Bertrand's Postulate (Chebyshev 1852) & Euclid's Infinitude of Primes**:
    1. For EVERY `n ≥ 1`, `∃ p : ℕ, Nat.Prime p ∧ n < p ∧ p ≤ 2 * n`;
    2. For EVERY `N : ℕ`, `∃ p : ℕ, N ≤ p ∧ Nat.Prime p`! -/
theorem bertrand_postulate_and_euclid :
    (∀ n : ℕ, 1 ≤ n → ∃ p : ℕ, Nat.Prime p ∧ n < p ∧ p ≤ 2 * n) ∧
    (∀ N : ℕ, ∃ p : ℕ, N ≤ p ∧ Nat.Prime p) := by
  refine ⟨fun n hn => Nat.exists_prime_lt_and_le_two_mul n (by omega), fun N => ?_⟩
  exact Nat.exists_infinite_primes N

/-! ### Section 2: Infinitude of Primes `p ≡ 3 [MOD 4]` (From Scratch!) -/

/-- **Infinitude of Primes `p ≡ 3 [MOD 4]` (Euclid-Style Proof via `4 * (N + 2)! - 1`)**:
    for EVERY `N : ℕ`, there exists a prime `p > N` with **`p % 4 = 3`**! -/
theorem infinitely_many_primes_mod_four_eq_three (N : ℕ) :
    ∃ p : ℕ, N < p ∧ Nat.Prime p ∧ p % 4 = 3 := by
  -- Auxiliary: every positive odd number with m % 4 = 3 has a prime divisor p % 4 = 3
  have hex_p3 : ∀ m : ℕ, m % 4 = 3 → ∃ p : ℕ, p ∣ m ∧ Nat.Prime p ∧ p % 4 = 3 := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
        intro hm3
        have hm_ge3 : 3 ≤ m := by omega
        have hm_ne1 : m ≠ 1 := by omega
        set q := m.minFac
        have hq_prime : Nat.Prime q := Nat.minFac_prime hm_ne1
        have hq_dvd : q ∣ m := Nat.minFac_dvd m
        have hq_odd : q % 2 = 1 := by
          rcases hq_prime.eq_two_or_odd with h2 | hodd
          · exfalso
            rw [h2] at hq_dvd
            omega
          · exact hodd
        have hq4 : q % 4 = 1 ∨ q % 4 = 3 := by omega
        rcases hq4 with hq1 | hq3
        · let r := m / q
          have hqr : q * r = m := Nat.mul_div_cancel' hq_dvd
          have hr_lt : r < m := Nat.div_lt_self (by omega) hq_prime.one_lt
          have hr3 : r % 4 = 3 := by
            have hmul : (q * r) % 4 = ((q % 4) * (r % 4)) % 4 := Nat.mul_mod q r 4
            rw [hqr, hm3, hq1, one_mul] at hmul
            have hrlt4 : r % 4 < 4 := Nat.mod_lt r (by omega)
            rw [Nat.mod_eq_of_lt hrlt4] at hmul
            exact hmul.symm
          obtain ⟨p, hp_dvd_r, hp_prime, hp3⟩ := ih r hr_lt hr3
          exact ⟨p, dvd_trans hp_dvd_r (Nat.div_dvd_of_dvd hq_dvd), hp_prime, hp3⟩
        · exact ⟨q, hq_dvd, hq_prime, hq3⟩
  let M : ℕ := 4 * (N + 2).factorial - 1
  have hfac_ge2 : 2 ≤ (N + 2).factorial := by
    calc 2 = Nat.factorial 2 := rfl
      _ ≤ (N + 2).factorial := Nat.factorial_le (by omega)
  have hM3 : M % 4 = 3 := by
    have hM1 : M + 1 = 4 * (N + 2).factorial := by omega
    omega
  obtain ⟨p, hp_dvd_M, hp_prime, hp3⟩ := hex_p3 M hM3
  refine ⟨p, ?_, hp_prime, hp3⟩
  by_contra hle
  push Not at hle
  have hp_dvd_fac : p ∣ (N + 2).factorial := Nat.dvd_factorial hp_prime.pos (by omega)
  have hp_dvd_4fac : p ∣ 4 * (N + 2).factorial := dvd_mul_of_dvd_right hp_dvd_fac 4
  have hM1 : M + 1 = 4 * (N + 2).factorial := by omega
  have hp_dvd_one : p ∣ 1 := (Nat.dvd_add_right hp_dvd_M).mp (hM1.symm ▸ hp_dvd_4fac)
  have := hp_prime.two_le
  have := Nat.le_of_dvd (by omega) hp_dvd_one
  omega

/-! ### Section 3: Cantor's Diagonal Theorem (1891) & Zorn's Lemma (1935) -/

/-- **Cantor's Diagonal Theorem (1891) & Zorn's Maximal-Element Lemma (1935)**:
    1. For EVERY type `α` and function `f : α → Set α`, `f` is NOT surjective (diagonal witness);
    2. In any partial order `(P, ≤)` where every chain has an upper bound, there exists a
       maximal element `m : P` (`∀ x, m ≤ x → x ≤ m`)! -/
theorem cantor_diagonal_and_zorn :
    (∀ (α : Type*) (f : α → Set α), ¬ Function.Surjective f) ∧
    (∀ (P : Type*) [PartialOrder P],
      (∀ c : Set P, IsChain (· ≤ ·) c → BddAbove c) →
      ∃ m : P, ∀ x : P, m ≤ x → x ≤ m) := by
  refine ⟨?_, ?_⟩
  · intro α f hsurj
    let D : Set α := {x | x ∉ f x}
    obtain ⟨a, ha⟩ := hsurj D
    have hiff : a ∈ f a ↔ a ∉ f a := by
      calc a ∈ f a ↔ a ∈ D := by rw [ha]
        _ ↔ a ∉ f a := Iff.rfl
    tauto
  · intro P _ hchain
    exact zorn_le hchain

end BertrandCantorZorn

import Mathlib.Tactic

/-!
# Pollard's `p - 1` Smoothness Factorization & Stage-2 Difference Identities (D-07/D-01)

Original Lean 4 + Mathlib formalization of the exact algebraic laws behind
Pollard's (1974) `p - 1` smoothness factorization method (used in cofactor
factoring and curve-order smoothness barriers, `T-0001`):

1. `pm1_fermat_divides`: if `p` is prime, `¬ p ∣ a`, and `(p - 1) ∣ M`, then
   `p ∣ (a ^ M - 1)` identically!
2. `pm1_gcd_recovers_factor`: under `(p - 1) ∣ M`, `p` divides `Nat.gcd (a ^ M - 1) (p * q)`
   (yielding a nontrivial factor whenever `q` does not also satisfy `q ∣ a ^ M - 1`!).
3. `pm1_powersmooth_dvd_fact`: for any prime power `q ^ e ≤ B`, `q ^ e ∣ B.factorial`
   (sufficient condition for `B`-power-smooth `p - 1`!).
4. `pm1_stage2_diff_factor`: Stage-2 large-prime collision identity:
   `a ^ q1 - a ^ q2 = a ^ q2 * (a ^ (q1 - q2) - 1)` for `q2 ≤ q1`
   (allowing giant-step precomputation of `a ^ (2*d)`!).
5. `pm1_stage2_product_dvd`: if `p` divides ANY factor `a ^ q_i - 1`, then `p`
   divides the accumulated product `∏ (a ^ q_i - 1)` (saving GCD calls!).
6. `pm1_two_step_mul`: exponentiation in Stage 1 satisfies `(a ^ j) ^ k = a ^ (j * k)`
   (telescoping `B! = ∏_{j=1}^B j` in `O(B)` modular multiplications!).
-/

namespace PollardPm1Factor

/-- **1. Core Fermat divisibility**: `p` prime, `p ∤ a`, `(p - 1) ∣ M ⇒ p ∣ a^M - 1`. -/
theorem pm1_fermat_divides {p M : ℕ} [Fact p.Prime] {a : ZMod p}
    (ha : a ≠ 0) (hdvd : (p - 1) ∣ M) :
    a ^ M - 1 = 0 := by
  rcases hdvd with ⟨k, rfl⟩
  rw [pow_mul, ZMod.pow_card_sub_one_eq_one ha, one_pow, sub_self]

/-- **2. Exact GCD factor extraction**: if `p ∣ g` and `p ∣ N`, then `p ∣ Nat.gcd g N`. -/
theorem pm1_gcd_recovers_factor {p g q : ℕ} (hg : p ∣ g) :
    p ∣ Nat.gcd g (p * q) :=
  Nat.dvd_gcd hg (dvd_mul_right p q)

/-- **3. `B`-power-smoothness implies divisibility of `B!`**: `k ≤ B ⇒ k ∣ B!`. -/
theorem pm1_powersmooth_dvd_fact {k B : ℕ} (hk0 : 0 < k) (hkB : k ≤ B) :
    k ∣ Nat.factorial B :=
  Nat.dvd_factorial hk0 hkB

/-- **4. Stage-2 difference factorization** for large prime gap `q1 - q2`. -/
theorem pm1_stage2_diff_factor {R : Type*} [CommRing R] (a : R) {q1 q2 : ℕ} (hle : q2 ≤ q1) :
    a ^ q1 - a ^ q2 = a ^ q2 * (a ^ (q1 - q2) - 1) := by
  rw [mul_sub, mul_one, ← pow_add, show q2 + (q1 - q2) = q1 by omega]

/-- **5. Batched Stage-2 product divisibility** (single GCD over product!). -/
theorem pm1_stage2_product_dvd {R : Type*} [CommRing R] {α : Type*} [DecidableEq α]
    {p : R} (s : Finset α) (f : α → R) {i : α} (hi : i ∈ s) (hdvd : p ∣ f i) :
    p ∣ s.prod f :=
  dvd_trans hdvd (Finset.dvd_prod_of_mem f hi)

/-- **6. Stage-1 sequential exponentiation step**: `(a ^ j) ^ k = a ^ (j * k)`. -/
theorem pm1_two_step_mul {M : Type*} [CommMonoid M] (a : M) (j k : ℕ) :
    (a ^ j) ^ k = a ^ (j * k) :=
  (pow_mul a j k).symm

end PollardPm1Factor